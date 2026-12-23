/-
The idempotent of a block of rungs splits through a thick rung.
-/
import Canon.Lemmas.FoamCategories.Foamation.GenFoamIdeal
import Canon.Lemmas.FoamCategories.Foamation.GeneratorDegrees
import Canon.Lemmas.FoamCategories.Invariance.AdjointLadders
import Canon.Lemmas.FoamCategories.Invariance.FoamRetracts
import Canon.Lemmas.FoamCategories.Invariance.LadderHecke
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint
import Canon.Lemmas.KacMoody.AdjunctionDegree
import Canon.Lemmas.KacMoody.BlockMate
import Canon.Lemmas.KacMoody.SerreMate

/-!
# Retracts of blocks

* `FoamCat.exists_cut_block`: the labels around a block through bounded weights.
* `FoamCat.RespectsRelations.hasRetract_block_up`: upward blocks.
* `FoamCat.RespectsRelations.exists_hasRetract_blockIdem`: both directions.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody FoamCat.FoamHomogeneous

noncomputable section

/-- A ring homomorphism maps products of dots to products of dots. -/
theorem KLRAlgebra.map_nilStair_ringHom {A B : Type*} [Semiring A] [Semiring B] (F : A →+* B)
    (X : ℕ → A) : ∀ m, F (KLRAlgebra.nilStair X m) = KLRAlgebra.nilStair (fun a => F (X a)) m
  | 0 => map_one F
  | m + 1 => by
    have hd : ∀ j, F (KLRAlgebra.nilDots X j) = KLRAlgebra.nilDots (fun a => F (X a)) j := by
      intro j
      induction j with
      | zero => exact map_one F
      | succ j ih => rw [KLRAlgebra.nilDots_succ, KLRAlgebra.nilDots_succ, map_mul, ih]
    rw [KLRAlgebra.nilStair_succ, KLRAlgebra.nilStair_succ, map_mul, hd,
      KLRAlgebra.map_nilStair_ringHom F X m]

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin (m - 1)} {L R : List ℕ} {A r f : ℕ}
  {lam : Fin m → ℤ}

/-- Merging the `r` rungs of a ladder has degree `-r (r - 1) / 2`. -/
theorem isDeg_thickMerge : ∀ r f : ℕ, IsDeg (thickMerge k L A R r f) (-(r.choose 2 : ℤ))
  | 0, _ => isDeg_one
  | 1, _ => isDeg_one
  | r + 2, f => by
    rw [thickMerge, rungsMerge, swapUp]
    refine of_eq (isDeg_mul (isDeg_whisk _ _ (isDeg_thickMerge (r + 1) (1 + f))) (isDeg_mul
      (isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_pieceCell ..))
      (isDeg_whisk _ _ (isDeg_mergeCoassoc ..))) (isDeg_whisk _ _ (isDeg_pieceCell ..)))
      (isDeg_whisk _ _ (isDeg_pieceCell ..)))) ?_
    simp only [FoamGen.degree]
    rw [show (r + 2).choose 2 = (r + 1).choose 2 + (r + 1) by
      rw [Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right, add_comm]]
    push_cast
    ring

/-- The labels around an upward block that joins two bounded weights. -/
theorem exists_cut_block (i : Fin (m - 1)) (r : ℕ) (h : IsBounded n lam)
    (h' : IsBounded n (wordAct (act (glRoot m)) (List.replicate r (1, i)) lam)) :
    ∃ L A f R, labels lam = L ++ A :: (r + f) :: R ∧ L.length = (i : ℕ) ∧ A + r ≤ n ∧
      r + f ≤ n := by
  have hi : (i : ℕ) + 1 < m := by omega
  have key : ∀ r : ℕ, ∀ t, wordAct (act (glRoot m)) (List.replicate r (1, i)) lam t =
      lam t + r * signedRoot 1 i t := by
    intro r t
    induction r with
    | zero => simp [wordAct_nil]
    | succ r ih =>
      rw [List.replicate_succ, wordAct_cons, show ∀ μ : Fin m → ℤ,
        act (glRoot m) (1, i) μ t = μ t + signedRoot 1 i t from fun _ => rfl, ih]
      push_cast
      ring
  have hl := h' ⟨i, by omega⟩
  have hr := h' ⟨i + 1, hi⟩
  have hl₀ := h ⟨i, by omega⟩
  have hr₀ := h ⟨i + 1, hi⟩
  rw [key, signedRoot_apply, if_pos rfl] at hl
  rw [key, signedRoot_apply, if_neg (by simp), if_pos rfl] at hr
  simp only [Units.val_one, mul_neg, mul_one] at hl hr
  refine ⟨_, (lam ⟨i, by omega⟩).toNat, (lam ⟨i + 1, hi⟩).toNat - r, _,
    (labels_eq_cut₂ lam i hi).trans (by
      rw [show r + ((lam ⟨i + 1, hi⟩).toNat - r) = (lam ⟨i + 1, hi⟩).toNat by omega]),
    by simp [labels]; omega, by omega, by omega⟩

/-- Endomorphisms of equal words. -/
def WebsFrom.endCongr {o : Option (List ℕ)} {x y : WebsFrom k n o} (e : x.word = y.word) :
    End x →+* End y := by
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := y
  obtain rfl : a = b := e
  exact RingHom.id _

/-- The class of a foam on equal words. -/
theorem WebsFrom.endCongr_hom {o : Option (List ℕ)} {x y : WebsFrom k n o} (e : x.word = y.word)
    {p : FoamCell k} (hp : p ∈ foamCells k n o x.word x.word) :
    WebsFrom.endCongr e (WebsFrom.hom p hp) = WebsFrom.hom p (e ▸ hp) := by
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := y
  obtain rfl : a = b := e
  rfl

/-- The foam of the idempotent of a block has degree zero. -/
theorem isDeg_diagramFoam_blockIdem (lam : Fin m → ℤ) (ε : ℤˣ) (i : Fin (m - 1)) (r : ℕ) :
    IsDeg (diagramFoam n k lam (blockIdem k (glRoot m) lam ε i r [] [])) 0 :=
  ⟨genFoam_mem_homogeneousPart (fun g hd hc => (isDeg_foamationImage g hd hc).mem)
    (blockIdem_mem_cells lam ε i r [] [])
    (blockIdem_mem_homogeneousPart (QuantumGroup.glCartan m) _
      (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) lam ε i r [] [])⟩

/-- An idempotent class split by a homogeneous merge and a section gives a retract. -/
theorem HasRetractOfDeg.of_splits {o : Option (List ℕ)} {x y : WebsFrom k n o} {u v e : FoamCell k}
    (hu : u ∈ foamCells k n o y.word x.word) (hv : v ∈ foamCells k n o x.word y.word)
    (he : e ∈ foamCells k n o x.word x.word) {d : ℤ} (dv : IsDeg v d) (de : IsDeg e 0)
    {φ : x ⟶ x} (hφ : WebsFrom.hom e he = φ)
    (h₁ : (WebsFrom.hom u hu ≫ φ) ≫ WebsFrom.hom v hv = 𝟙 y)
    (h₂ : WebsFrom.hom v hv ≫ WebsFrom.hom u hu ≫ φ = φ) :
    HasRetractOfDeg k n o x.word y.word e d := by
  subst hφ
  exact HasRetractOfDeg.of_isDeg_right (mul_mem_cells hu he) hv dv de (WebsFrom.hom_eq_hom_iff.1 h₁)
    (WebsFrom.hom_eq_hom_iff.1 h₂)

/-- An idempotent class split by the class of a foam and a homogeneous one gives a retract. -/
theorem HasRetractOfDeg.of_hom {o : Option (List ℕ)} {x y : WebsFrom k n o} {u v e : FoamCell k}
    (hu : u ∈ foamCells k n o y.word x.word) (hv : v ∈ foamCells k n o x.word y.word)
    (he : e ∈ foamCells k n o x.word x.word) {d : ℤ} (dv : IsDeg v d) (de : IsDeg e 0)
    (h₁ : WebsFrom.hom u hu ≫ WebsFrom.hom v hv = 𝟙 y)
    (h₂ : WebsFrom.hom v hv ≫ WebsFrom.hom u hu = WebsFrom.hom e he) :
    HasRetractOfDeg k n o x.word y.word e d :=
  HasRetractOfDeg.of_isDeg_right hu hv dv de (WebsFrom.hom_eq_hom_iff.1 h₁)
    (WebsFrom.hom_eq_hom_iff.1 h₂)

/-- Homogeneous diagrams go to homogeneous foams. -/
theorem isDeg_diagramFoam {a : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))} {γ : GlCell k m}
    {d : ℤ} (hγ : γ ∈ glCells k a x y) (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) d) :
    IsDeg (diagramFoam n k a γ) d :=
  ⟨genFoam_mem_homogeneousPart (fun g hd hc => (isDeg_foamationImage g hd hc).mem) hγ hd⟩

/-- The relations of the categorified quantum group of `gl_m` are homogeneous. -/
theorem glRel_homogeneous (k : Type u) [CommRing k] (lam : Fin m → ℤ)
    (x y : List (Letter (Fin (m - 1)))) (ρ : GlCell k m)
    (hρ : ρ ∈ coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y)
    (_ : ρ ∈ glCells k lam x y) : ∃ d, ρ ∈ PreCell.homogeneousPart k (glDegree m) d :=
  hρ.elim (coreRel_homogeneous _ (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
      (isHomogeneous_of_isWeightedHomogeneous _ (glQ_isWeightedHomogeneous k))
      (fun i => glQ_self k i) lam x y)
    (extendedRel_homogeneous (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
      (glBubble k m) lam x y)

/-- A block of letters `F_i` back along an upward block passes through bounded weights. -/
theorem wordBounded_block_down (i : Fin (m - 1)) : ∀ (r : ℕ) {nu : Fin m → ℤ},
    WordBounded n (List.replicate r (1, i)) nu →
      IsBounded n (wtUp (glRoot m) i nu r) ∧
        WordBounded n (List.replicate r (-1, i)) (wtUp (glRoot m) i nu r)
  | 0, _, h => ⟨h, h⟩
  | r + 1, nu, h => by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨hb, hw⟩ := wordBounded_block_down i r h₁
    rw [wordAct_replicate_up] at h₂
    have e : act (glRoot m) (1, i) (wtUp (glRoot m) i nu r) = wtUp (glRoot m) i nu (r + 1) := by
      simp [act, wtUp]
    rw [e] at h₂
    refine ⟨h₂, ?_⟩
    rw [WordBounded, show List.replicate (r + 1) ((-1 : ℤˣ), i) = List.replicate r (-1, i) ++
      [(-1, i)] from List.replicate_succ', Translation.good_append]
    have e' : act (glRoot m) (-1, i) (wtUp (glRoot m) i nu (r + 1)) = wtUp (glRoot m) i nu r := by
      simp [act, wtUp]
    refine ⟨⟨h₂, ?_⟩, ?_⟩
    · rw [wordAct_nil, e']
      exact hb
    · rw [wordAct_cons, wordAct_nil, e']
      exact hw

variable (hR : RespectsRelations k n m)

include hR

/-- An equation between 2-morphisms gives one between their foams. -/
theorem RespectsRelations.foamEq_of_comp_eq {a b : GlPresented k m} {f : a ⟶ b}
    {x y z : End f} {p q s : FoamCell k} {hp hq hs}
    (hx : hR.endFoam f x = WebsFrom.hom p hp) (hy : hR.endFoam f y = WebsFrom.hom q hq)
    (hz : hR.endFoam f z = WebsFrom.hom s hs) (h : CategoryStruct.comp x y = z) :
    FoamEq k n (weightLabels n a.as) (rungWord n f.1 a.as) (rungWord n f.1 a.as) (p * q) s := by
  have e := (map_mul (hR.endFoam f) y x).symm.trans ((congrArg (hR.endFoam f) h).trans hz)
  rw [hx, hy] at e
  exact WebsFrom.hom_eq_hom_iff.1 e

/-- The foams of the dots and crossings of an upward block, as a ring map. -/
theorem RespectsRelations.exists_endLadder {b : GlPresented k m}
    (F : (PresentedBicategory.mk lam : GlPresented k m) ⟶ b)
    (hF : F.1 = [] ++ List.replicate r (1, i) ++ []) (hi : L.length = i) (h : IsBounded n lam)
    (hd : labels lam = L ++ A :: (r + f) :: R) (hA : A + r ≤ n)
    (ho : weightLabels n lam = ladderLabels L A r f R)
    (hw : rungWord n F.1 lam = ladder L A r f) :
    ∃ C : End F →+* End (⟨ladder L A r f⟩ : WebsFrom k n (weightLabels n lam)),
      (∀ (γ : GlCell k m) (hγ : γ ∈ glCells k lam F.1 F.1),
        C (toEnd F γ) = WebsFrom.hom (diagramFoam n k lam γ) (hw ▸ diagramFoam_mem hγ)) ∧
      C (KLRAlgebra.nilStair (blockDot F 1 i [] [] r) r) =
        KLRAlgebra.nilStair (ladderDotEnd k (weightLabels n lam) L A R r f hA ho) r ∧
      C (KLRAlgebra.nilLong (blockCross F 1 i [] [] r) r) =
        KLRAlgebra.nilLong (ladderCrossEnd k (weightLabels n lam) L A R r f hA ho) r := by
  obtain ⟨C, hC⟩ : ∃ C : End F →+* End (⟨ladder L A r f⟩ : WebsFrom k n (weightLabels n lam)),
      ∀ (γ : GlCell k m) (hγ : γ ∈ glCells k lam F.1 F.1),
        C (toEnd F γ) = WebsFrom.hom (diagramFoam n k lam γ) (hw ▸ diagramFoam_mem hγ) :=
    ⟨(WebsFrom.endCongr (x := glLadder (k := k) n F) hw).comp (hR.endFoam F), fun γ hγ => by
      rw [RingHom.comp_apply, RespectsRelations.endFoam_toEnd hR (f := F) hγ]
      exact WebsFrom.endCongr_hom _ _⟩
  refine ⟨C, hC, ?_, ?_⟩
  · rw [KLRAlgebra.map_nilStair_ringHom C]
    refine KLRAlgebra.nilStair_congr fun j hj => ?_
    have hm := strandDot_mem_of_eq F 1 i [] [] r hF (Nat.lt_of_succ_lt hj)
    simp only [List.nil_append, List.append_nil] at hm
    simp only [blockDot, List.nil_append, List.append_nil]
    rw [hC _ hm]
    exact WebsFrom.hom_congr (diagramFoam_blockDot hi h hd hA (Nat.lt_of_succ_lt hj))
  · rw [KLRAlgebra.map_nilLong C]
    refine KLRAlgebra.nilLong_congr fun j hj => ?_
    have hm := strandCross_mem_of_eq F 1 i [] [] r hF hj
    simp only [List.nil_append, List.append_nil] at hm
    simp only [blockCross, List.nil_append, List.append_nil]
    rw [hC _ hm]
    exact WebsFrom.hom_congr (diagramFoam_blockCross hi h hd hA hj)

/-- **Both idempotents of an upward block split through the thick rung**: that of the block and
that lifted from Rouquier's category `B`. -/
theorem RespectsRelations.hasRetract_block_up (hi : L.length = i) (h : IsBounded n lam)
    (hd : labels lam = L ++ A :: (r + f) :: R) (hA : A + r ≤ n) (hf : r + f ≤ n) :
    HasRetractOfDeg k n (weightLabels n lam) (rungWord n (List.replicate r (1, i)) lam)
        (eRung L A f r) (diagramFoam n k lam (blockIdem k (glRoot m) lam 1 i r [] []))
        (-(r.choose 2 : ℤ)) ∧
      HasRetractOfDeg k n (weightLabels n lam) (rungWord n (List.replicate r (1, i)) lam)
        (eRung L A f r) (diagramFoam n k lam
          (halfUp k (glRoot m) lam (halfStair k i r * halfLong k i r))) (r.choose 2 : ℤ) := by
  obtain ⟨-, -, -, hw⟩ := rungWord_replicate_of_cut hi h hd hA
  have ho := weightLabels_of_cut (n := n) h hd
  have hN := hR.isNilHecke_ladder hi h hd hA
  obtain ⟨S, hS⟩ := exists_ladderLong_eq_merge_comp (k := k) hA hf ho fun r' f' h₁ h₂ e =>
    hR.isNilHecke_ladder hi h (r := r') (f := f') (by rw [hd, e]) h₁
  let F := Eb (glRoot m) leftReg leftDom leftCod
    (fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y)
    i lam r
  have hF : F.1 = [] ++ List.replicate r (1, i) ++ [] := Eb_val' ..
  have hF' : F.1 = List.replicate r (1, i) := Eb_val ..
  have hwF : rungWord n F.1 lam = ladder L A r f := by rw [hF', hw]
  obtain ⟨C, hC, hSt, hLg⟩ := hR.exists_endLadder F hF hi h hd hA ho hwF
  have hc : blockIdem k (glRoot m) lam 1 i r [] [] ∈ glCells k lam F.1 F.1 := by
    rw [hF]; exact blockIdem_mem_cells _ _ _ _ _ _
  have hup : F.1 = upWord (List.replicate r i) := by rw [hF', upWord_replicate]
  have hst : halfUp k (glRoot m) lam (halfStair k i r) ∈ glCells k lam F.1 F.1 := by
    rw [hup]; exact halfUp_mem_cells lam (halfStair_mem_cells i r)
  have hlg : halfUp k (glRoot m) lam (halfLong k i r) ∈ glCells k lam F.1 F.1 := by
    rw [hup]; exact halfUp_mem_cells lam (halfLong_mem_cells i r)
  have hbn : halfUp k (glRoot m) lam (halfStair k i r * halfLong k i r) ∈
      glCells k lam F.1 F.1 := by
    rw [hup]
    exact halfUp_mem_cells lam (mul_mem_cells (halfStair_mem_cells i r) (halfLong_mem_cells i r))
  have he := congrArg C (toEnd_blockIdem_eq_nil F 1 i [] [] r hF)
  rw [map_mul, hC _ hc, hSt, show blockNilCross F 1 i [] [] r = blockCross F 1 i [] [] r from rfl,
    hLg, End.mul_def] at he
  have he' := congrArg C (toEnd_Eb_halfUp_stair_mul_long (Q := glQ k m)
    (fun _ _ _ => Set.subset_union_left) i (glQ_self k i) lam r)
  replace he' := (hC _ hbn).symm.trans (he'.trans (map_mul C _ _))
  rw [hSt, hLg, End.mul_def] at he'
  have hs := (congrArg (toEnd F) (halfUp_halfStair (Ex := LeftGen (Fin (m - 1)) (Fin m → ℤ))
    (k := k) (α := glRoot m) lam i r)).trans (toEnd_stairDots F 1 i [] [] r hF)
  replace hs := congrArg C hs
  rw [hC _ hst, hSt] at hs
  have hl := ((toEnd_halfUp_halfLong (Q := glQ k m) (fun _ _ _ => Set.subset_union_left) F i
    (glQ_self k i) r hF).trans (toEnd_longCross F 1 i [] [] r hF))
  replace hl := congrArg C hl
  rw [hC _ hlg, hLg] at hl
  have hu : thickSplit k L A R r f * ladderStair k L A R r f ∈
      foamCells k n (weightLabels n lam) (eRung L A f r) (ladder L A r f) := by
    rw [ho]; exact mul_mem_cells (thickSplit_mem hA hf) (ladderStair_mem hA)
  have hv : thickMerge k L A R r f ∈
      foamCells k n (weightLabels n lam) (ladder L A r f) (eRung L A f r) := by
    rw [ho]; exact thickMerge_mem hA hf
  have hse : WebsFrom.hom (x := ⟨eRung L A f r⟩) (y := ⟨ladder L A r f⟩) _ hu ≫
      WebsFrom.hom (x := ⟨ladder L A r f⟩) (y := ⟨eRung L A f r⟩) _ hv = 𝟙 _ := by
    rw [WebsFrom.hom_comp_hom]
    refine WebsFrom.hom_eq_hom_iff.2 ?_
    rw [ho]
    exact thickSplit_mul_stair_mul_thickMerge hA hf
  have hU : ∀ a, a + 1 < r → (ladderCrossEnd k (weightLabels n lam) L A R r f hA ho a) ≫
      WebsFrom.hom (x := ⟨ladder L A r f⟩) (y := ⟨eRung L A f r⟩) _ hv = 0 := fun a _ => by
    rw [ladderCrossEnd, WebsFrom.hom_comp_hom]
    refine WebsFrom.hom_eq_zero_iff.2 ?_
    rw [ho]
    exact ladderCross_mul_thickMerge hA hf
  obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := merge_splits hN hse hU hS
  have hdeg := isDeg_thickMerge (k := k) (L := L) (A := A) (R := R) r f
  have dst := isDeg_diagramFoam (n := n) hst (halfUp_mem_homogeneousPart
    (QuantumGroup.glCartan m) _ _ lam (halfStair_mem_homogeneousPart _ i r))
  have dbn := isDeg_diagramFoam (n := n) hbn (halfUp_mem_homogeneousPart
    (QuantumGroup.glCartan m) _ _ lam (halfStair_mul_halfLong_mem_homogeneousPart _ i r))
  rw [hw]
  refine ⟨HasRetractOfDeg.of_splits (x := ⟨ladder L A r f⟩) (y := ⟨eRung L A f r⟩) hu hv
    (hwF ▸ diagramFoam_mem hc) hdeg (isDeg_diagramFoam_blockIdem lam 1 i r) he e₁ e₂, ?_⟩
  rw [← he', ← hs, ← hl, WebsFrom.hom_comp_hom, WebsFrom.hom_comp_hom] at e₄
  rw [← hs, ← hl, WebsFrom.hom_comp_hom, WebsFrom.hom_comp_hom] at e₃
  exact HasRetractOfDeg.of_hom (x := ⟨ladder L A r f⟩) (y := ⟨eRung L A f r⟩)
    _ _ (hwF ▸ diagramFoam_mem hbn) (of_eq (isDeg_mul dst hdeg) (by
      rw [show (QuantumGroup.glCartan m).pairing i i = 2 by
        simp [QuantumGroup.CartanDatum.pairing, QuantumGroup.CartanDatum.cartan_diag,
          show (QuantumGroup.glCartan m).d i = 1 from rfl]]
      ring)) dbn e₃ e₄

/-- **The idempotent of a downward block splits through the reversed thick rung.** -/
theorem RespectsRelations.hasRetract_block_down (hi : L.length = i) (h : IsBounded n lam)
    (hd : labels lam = L ++ A :: (r + f) :: R) (hA : A + r ≤ n) (hf : r + f ≤ n) :
    HasRetractOfDeg k n (weightLabels n (wtUp (glRoot m) i lam r))
      (rungWord n (List.replicate r (-1, i)) (wtUp (glRoot m) i lam r)) (fRung L A f r)
      (diagramFoam n k (wtUp (glRoot m) i lam r)
        (blockIdem k (glRoot m) (wtUp (glRoot m) i lam r) (-1) i r [] []))
      (-(r.choose 2 : ℤ)) := by
  obtain ⟨hwb, hb, hl, hw⟩ := rungWord_replicate_of_cut hi h hd hA
  obtain ⟨-, hwd⟩ := wordBounded_block_down i r hwb
  rw [wordAct_replicate_up] at hb hl
  let Rl := fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y
  let F := Eb (glRoot m) leftReg leftDom leftCod Rl i lam r
  let G := Fb (glRoot m) leftReg leftDom leftCod Rl i lam r
  have hR' : ∀ lam x y, coreRel k (glRoot m) (glQ k m) lam x y ⊆ Rl lam x y :=
    fun _ _ _ => Set.subset_union_left
  have hF : F.1 = List.replicate r (1, i) := Eb_val ..
  have hG : G.1 = List.replicate r (-1, i) := Fb_val ..
  let adj := adjB (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) (glQ k m) hR' i lam r
  obtain ⟨γη, hη, dη, eη⟩ := (mem_grading_deg_iff _ _).1
    (adjB_unit_mem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR'
      (QuantumGroup.glCartan m) _
      (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (glRel_homogeneous k) i lam r)
  obtain ⟨γε, hε, dε, eε⟩ := (mem_grading_deg_iff _ _).1
    (adjB_counit_mem (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hR'
      (QuantumGroup.glCartan m) _
      (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (glRel_homogeneous k) i lam r)
  have hbF : WordBounded n F.1 lam := by rw [hF]; exact hwb
  have hbG : WordBounded n G.1 (wtUp (glRoot m) i lam r) := by rw [hG]; exact hwd
  have hX := hR.isWebAdjoint_of_adjunction (f := F) (g := G) hbF hbG adj eη.symm eε.symm
  have h₁ := isWebAdjoint_split (k := k) (L ++ [A]) r f R (n := n) hf
  have h₂ := isWebAdjoint_merge (k := k) L A r (f :: R) (n := n) hA
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂
  have hW := h₁.comp h₂
  have oa : weightLabels n lam = some (eraseZeros (L ++ A :: (r + f) :: R)) := by
    rw [weightLabels, if_pos h, hd]
  have ob : weightLabels n (wtUp (glRoot m) i lam r) =
      some (eraseZeros (L ++ (A + r) :: f :: R)) := by
    rw [weightLabels, if_pos hb, hl]
  rw [← oa, ← ob] at hW
  have hbn : halfUp k (glRoot m) lam (halfStair k i r * halfLong k i r) ∈
      glCells k lam F.1 F.1 := by
    rw [hF, ← upWord_replicate]
    exact halfUp_mem_cells lam (mul_mem_cells (halfStair_mem_cells i r) (halfLong_mem_cells i r))
  obtain ⟨hm, em⟩ := hR.endFoam_conjugateEquiv hbF hbG adj eη.symm eε.symm hbn
  have hr := (hR.hasRetract_block_up hi h hd hA hf).2
  rw [← hF] at hr
  have hmate := hr.mate hX hW (isDeg_diagramFoam hη dη) (isDeg_diagramFoam hε dε)
    (isDeg_mul (isDeg_pieceCell ..) (isDeg_whisk _ _ (isDeg_pieceCell ..)))
    (of_eq (isDeg_mul (isDeg_whisk _ _ (isDeg_pieceCell ..)) (isDeg_pieceCell ..))
      (by simp only [FoamGen.degree]; ring))
  have hc : blockIdem k (glRoot m) (wtUp (glRoot m) i lam r) (-1) i r [] [] ∈
      glCells k (wtUp (glRoot m) i lam r) G.1 G.1 := by
    rw [show G.1 = [] ++ List.replicate r (-1, i) ++ [] from Fb_val' ..]
    exact blockIdem_mem_cells _ _ _ _ _ _
  have eB := RespectsRelations.endFoam_toEnd hR (f := G) hc
  rw [← toEnd_of_mem F hbn] at em
  rw [← hG]
  have key := hmate.absorb (diagramFoam_mem hc) (isDeg_diagramFoam_blockIdem _ _ i r)
    (hR.foamEq_of_comp_eq (f := G) eB em em
      (blockIdem_comp_conjugateEquiv_halfUp hR' i (glQ_self k i) lam r))
    (hR.foamEq_of_comp_eq (f := G) em eB eB
      (conjugateEquiv_halfUp_comp_blockIdem hR' i (glQ_self k i) lam r))
  refine Eq.mp (congrArg (HasRetractOfDeg k n _ _ _ _) ?_) key
  simp only [FoamGen.degree, coroot_of_cut h hi hd,
    show (QuantumGroup.glCartan m).d i = 1 from rfl]
  push_cast
  ring

/-- **The idempotent of a block between bounded weights splits through a single web.** -/
theorem RespectsRelations.exists_hasRetract_blockIdem (ε : ℤˣ) (i : Fin (m - 1)) (r : ℕ)
    {lam : Fin m → ℤ} (h : IsBounded n lam)
    (h' : IsBounded n (wordAct (act (glRoot m)) (List.replicate r (ε, i)) lam)) :
    ∃ W, HasRetract k n (weightLabels n lam) (rungWord n (List.replicate r (ε, i)) lam) W
      (diagramFoam n k lam (blockIdem k (glRoot m) lam ε i r [] [])) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨L, A, f, R, hd, hi, hA, hf⟩ := exists_cut_block i r h h'
    exact ⟨_, _, (hR.hasRetract_block_up hi h hd hA hf).1⟩
  · obtain ⟨nu, rfl⟩ : ∃ nu, lam = wtUp (glRoot m) i nu r :=
      ⟨lam - r • glRoot m i, by rw [wtUp_eq, sub_add_cancel]⟩
    rw [wordAct_replicate, wtUp_eq] at h'
    replace h' : IsBounded n nu := by simpa using h'
    obtain ⟨L, A, f, R, hd, hi, hA, hf⟩ := exists_cut_block i r h'
      (by rw [wordAct_replicate_up]; exact h)
    exact ⟨_, _, hR.hasRetract_block_down hi h' hd hA hf⟩

end FoamCat

end
