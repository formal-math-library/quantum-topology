/-
The complex of a composite is a cube of resolutions up to homotopy.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.FoamCategories.Sl2.Resolution
import Canon.Lemmas.FoamCategories.Sl2.RickardCrossing
import Canon.Lemmas.FoamCategories.Sl2.WebComplex
import Canon.Lemmas.MatrixFactorization.ComplexEquiv

/-!
# The cube of resolutions of a composite

The complex of a composite is homotopy equivalent to a complex with one web for each choice of
smoothings, the resolution, whose differential is along each edge of the cube a saddle at the
crossing up to a sign.

## Main definitions

* `FoamCat.Sl2.cubeDegree`: the homological degree of a choice of smoothings.
* `FoamCat.Sl2.IsCubeMatrix`: signed saddles along the edges of the cube.

## Main results

* `FoamCat.Sl2.exists_webCube`: the cube of a composite.
-/

open CategoryTheory Bicategory Limits PresentedBicategory Function

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The homological degree of a smoothing of a block. -/
def Block.degree : Block m → Bool → ℤ
  | .ladder _, _ => 0
  | .crossing a, t => (if t then 1 else 0) - if a.1 = 1 then 0 else 1

/-- The homological degree of a choice of smoothings. -/
def cubeDegree : List (Block m) → (ℕ → Bool) → ℤ
  | [], _ => 0
  | b :: B, σ => b.degree (σ 0) + cubeDegree B fun n => σ (crossingCount [b] + n)

/-- The saddle of a crossing, from its 0-smoothing to its 1-smoothing, with the word `u` above and
`v` below, seen from `x`. -/
def saddle (x : Option (Labels m)) (u : List (Rung m)) (a : Step m) (v : List (Rung m)) : Cell m :=
  if a.1 = 1 then foamCell x u (.create a.down) v else foamCell x u (.annihilate a.down) v

/-- Writing rungs around the saddle of a crossing. -/
theorem whisk_saddle {x : Option (Labels m)} (u v u' : List (Rung m)) (a : Step m)
    (v' : List (Rung m)) :
    whisk ℤ u v (saddle (wordAct Rung.act v x) u' a v') = saddle x (u ++ u') a (v' ++ v) := by
  unfold saddle
  split_ifs <;> exact whisk_foamCell u v u' _ v'

/-- The smoothings of finitely many crossings, with 0-smoothings beyond them. -/
abbrev bits {c : ℕ} (s : Fin c → Bool) : ℕ → Bool := Function.extend Fin.val s fun _ => false

/-- The smoothing of one of the crossings. -/
theorem bits_val {c : ℕ} (s : Fin c → Bool) (i : Fin c) : bits s i.val = s i :=
  Fin.val_injective.extend_apply _ _ _

/-- Beyond the crossings the smoothing is the 0-smoothing. -/
theorem bits_of_le {c n : ℕ} (s : Fin c → Bool) (h : c ≤ n) : bits s n = false :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => by omega

/-- The matrix of a cube of resolutions: signed saddles along the edges, zero elsewhere. -/
def IsCubeMatrix (ℓ : Labels m) (B : List (Block m))
    (mat : (Fin (crossingCount B) → Bool) → (Fin (crossingCount B) → Bool) → Cell m) : Prop :=
  (∀ s t, mat s t ≠ 0 → ∃ c, s c = false ∧ t = update s c true) ∧
    ∀ s c, s c = false → ∃ B₁ a B₂, B = B₁ ++ .crossing a :: B₂ ∧ crossingCount B₁ = c.val ∧
      ∃ ε : ℤˣ, mat s (update s c true) = (ε : ℤ) • saddle (some ℓ)
        (resolve B₁ (bits s)) a (resolve B₂ fun n => bits s (c.val + 1 + n))

/-- The complex of a crossing is bounded. -/
theorem isBounded_crossingComplex (a : Step m) {μ : Labels m} (hl : μ a.left = 1)
    (hr : μ a.right = 1) : (crossingComplex a hl hr).IsBounded := by
  refine (Set.finite_Icc (-1 : ℤ) 1).subset fun p hp => ?_
  by_contra h
  refine hp ?_
  simp only [Set.mem_Icc] at h
  unfold crossingComplex
  split_ifs <;> exact HomologicalComplex.isZero_double_X _ _ p (by omega) (by omega)

/-- The complex of a crossing has the webs of its two smoothings and the saddle. -/
theorem isWebComplex_crossingComplex (a : Step m) {μ : Labels m} (hl : μ a.left = 1)
    (hr : μ a.right = 1) :
    IsWebComplex (crossingComplex a hl hr) (Block.crossing a).web (Block.crossing a).degree
      fun b b' => if !b && b' then saddle (some μ) [] a [] else 0 := by
  have : HasZeroObject (FoamZero.obj m (some μ) ⟶ FoamZero.obj m (some μ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  have hd : ∀ ν, wordAct Rung.act ([] : List (Rung m)) (some μ) = some ν →
      1 - (a.down.1 : ℤ) * a.down.gap ν = 1 := fun ν hν => by
    obtain rfl := Option.some.inj hν
    have h1 : μ a.down.left = 1 := hl
    have h2 : μ a.down.right = 1 := hr
    simp [Step.gap, h1, h2]
  unfold crossingComplex
  by_cases ha : a.1 = 1
  · rw [if_pos ha]
    refine (isWebComplex_double (t₀ := 0) (t₁ := -1) rfl (wordAct_iWord a hl hr)
      (c := foamCell (some μ) [] (.create a.down) [])
      (cellsDeg_of_eq (foamCell_mem_cellsDeg rfl rfl hd) (by norm_num)) rfl _ (by simp)
      rfl).reindex (Equiv.refl Bool) ?_ ?_ ?_
    all_goals intro t
    · cases t <;> (simp [Block.web, ha]; try rfl)
    · cases t <;> simp [Block.degree, ha]
    · intro t'
      simp [saddle, ha]
  · rw [if_neg ha]
    refine (isWebComplex_double (t₀ := 1) (t₁ := 0) (wordAct_iWord a hl hr) rfl
      (c := foamCell (some μ) [] (.annihilate a.down) [])
      (cellsDeg_of_eq (foamCell_mem_cellsDeg rfl rfl hd) (by norm_num)) rfl _ (by simp)
      (by simp)).reindex (Equiv.refl Bool) ?_ ?_ ?_
    all_goals intro t
    · cases t <;> (simp [Block.web, ha]; try rfl)
    · cases t <;> simp [Block.degree, ha]
    · intro t'
      simp [saddle, ha]

variable {ℓ : Labels m} {B : List (Block m)} {v : List (Rung m)} {μ ν : Labels m}
  {K : BoundedHomComplex (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some μ))}
  {L : BoundedHomComplex (FoamZero.obj m (some μ)) (FoamZero.obj m (some ν))}
  {mat : (Fin (crossingCount B) → Bool) → (Fin (crossingCount B) → Bool) → Cell m}

/-- **A ladder on top of a cube.** -/
theorem exists_cube_cons_ladder
    (hK : IsWebComplex K.1 (fun s => resolve B (bits s)) (fun s => cubeDegree B (bits s)) mat)
    (hmat : IsCubeMatrix ℓ B mat)
    (hL : IsWebComplex L.1 (fun _ : PUnit.{1} => v) (fun _ => 0) fun _ _ => 0) :
    ∃ mat', IsWebComplex (hcompComplex K L).1
        (fun s : Fin (crossingCount (Block.ladder v :: B)) → Bool =>
          resolve (Block.ladder v :: B) (bits s))
        (fun s => cubeDegree (Block.ladder v :: B) (bits s)) mat' ∧
      IsCubeMatrix ℓ (Block.ladder v :: B) mat' := by
  have hc : crossingCount (Block.ladder v :: B) = crossingCount B := by
    simp [crossingCount, Block.isCrossing]
  let e := Equiv.arrowCongr (finCongr hc) (Equiv.refl Bool)
  have hbits : ∀ s : Fin (crossingCount (Block.ladder v :: B)) → Bool,
      bits (e s) = fun n => bits s (crossingCount [Block.ladder v] + n) := fun s => by
    funext n
    have h1 : crossingCount [Block.ladder v] + n = n := by
      simp [crossingCount, Block.isCrossing]
    rw [h1]
    by_cases hn : n < crossingCount B
    · rw [show n = (⟨n, hn⟩ : Fin (crossingCount B)).val from rfl, bits_val]
      exact (bits_val s ⟨n, hc ▸ hn⟩).symm
    · rw [bits_of_le _ (not_lt.1 hn), bits_of_le _ (hc ▸ not_lt.1 hn)]
  refine ⟨fun s t => whisk ℤ v [] (mat (e s) (e t)),
    (hK.hcomp hL).reindex (e.trans (Equiv.prodPUnit _).symm) (fun s => ?_) (fun s => ?_)
      (fun s t => (if_pos rfl).symm), fun s t h => ?_, fun s c hs => ?_⟩
  · simp [resolve, Block.web, hbits]
  · simp [cubeDegree, Block.degree, hbits]
  · have h' : mat (e s) (e t) ≠ 0 := fun h0 => h (by simp [h0])
    obtain ⟨c, hc₁, hc₂⟩ := hmat.1 _ _ h'
    obtain ⟨c, rfl⟩ := (finCongr hc).surjective c
    exact ⟨c, hc₁, e.injective (hc₂.trans (Function.update_comp_equiv _ _ _ _).symm)⟩
  · obtain ⟨B₁, a, B₂, hB, hcount, ε, hε⟩ := hmat.2 (e s) (finCongr hc c) hs
    refine ⟨.ladder v :: B₁, a, B₂, by rw [hB]; rfl,
      by simpa [crossingCount, Block.isCrossing] using
        (show crossingCount B₁ = c.val from hcount), ε, ?_⟩
    have hupd : e (update s c true) = update (e s) (finCongr hc c) true :=
      Function.update_comp_equiv _ _ _ _
    show whisk ℤ v [] (mat (e s) (e (update s c true))) = _
    rw [hupd, hε, map_zsmul, hbits]
    congr 1
    refine (whisk_saddle (x := some ℓ) v [] _ a _).trans ?_
    simp [resolve, Block.web, crossingCount, Block.isCrossing]
    rfl

/-- **A crossing on top of a cube.** -/
theorem exists_cube_cons_crossing {a : Step m}
    {L : BoundedHomComplex (FoamZero.obj m (some μ)) (FoamZero.obj m (some μ))}
    (hres : ∀ σ, wordAct Rung.act (resolve B σ) (some ℓ) = some μ)
    (hK : IsWebComplex K.1 (fun s => resolve B (bits s)) (fun s => cubeDegree B (bits s)) mat)
    (hmat : IsCubeMatrix ℓ B mat)
    (hL : IsWebComplex L.1 (Block.crossing a).web (Block.crossing a).degree
      fun b b' => if !b && b' then saddle (some μ) [] a [] else 0) :
    ∃ mat', IsWebComplex (hcompComplex K L).1
        (fun s : Fin (crossingCount (Block.crossing a :: B)) → Bool =>
          resolve (Block.crossing a :: B) (bits s))
        (fun s => cubeDegree (Block.crossing a :: B) (bits s)) mat' ∧
      IsCubeMatrix ℓ (Block.crossing a :: B) mat' := by
  have hc : crossingCount (Block.crossing a :: B) = crossingCount B + 1 := by
    simp [crossingCount, Block.isCrossing, List.countP_cons]
  let e := ((Equiv.arrowCongr (finCongr hc) (Equiv.refl Bool)).trans
    (Fin.consEquiv fun _ => Bool).symm).trans (Equiv.prodComm _ _)
  have he₂ : ∀ s, (e s).2 = s (finCongr hc.symm 0) := fun s => rfl
  have he₁ : ∀ s i, (e s).1 i = s (finCongr hc.symm i.succ) := fun s i => rfl
  have hhead : ∀ s, bits s 0 = (e s).2 := fun s => bits_val s (finCongr hc.symm 0)
  have htail : ∀ s, bits (e s).1 = fun n => bits s (crossingCount [Block.crossing a] + n) :=
    fun s => by
      funext n
      have h1 : crossingCount [Block.crossing a] + n = n + 1 := by
        simp [crossingCount, Block.isCrossing]; omega
      rw [h1]
      by_cases hn : n < crossingCount B
      · rw [show n = (⟨n, hn⟩ : Fin (crossingCount B)).val from rfl, bits_val, he₁]
        exact (bits_val s (finCongr hc.symm ⟨n + 1, by omega⟩)).symm
      · rw [bits_of_le _ (not_lt.1 hn), bits_of_le _ (by omega)]
  have hflip : ∀ s i, e (update s (finCongr hc.symm i.succ) true) =
      (update (e s).1 i true, (e s).2) := fun s i => by
    refine Prod.ext (funext fun j => ?_) ?_
    · rw [he₁]
      show _ = update (e s).1 i true j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [update_of_ne hj, update_of_ne, he₁]
        simpa using hj
    · rw [he₂, update_of_ne (by simp [(Fin.succ_ne_zero i).symm]), he₂]
  have hflip₀ : ∀ s, e (update s (finCongr hc.symm 0) true) = ((e s).1, true) := fun s => by
    refine Prod.ext (funext fun j => ?_) ?_
    · rw [he₁, update_of_ne (by simp), he₁]
    · rw [he₂, update_self]
  refine ⟨fun s t => if (e s).2 = (e t).2 then
      whisk ℤ ((Block.crossing a).web (e s).2) [] (mat (e s).1 (e t).1)
    else if (e s).1 = (e t).1 then ((cubeDegree B (bits (e s).1)).negOnePow : ℤ) •
      whisk ℤ [] (resolve B (bits (e s).1))
        (if !(e s).2 && (e t).2 then saddle (some μ) [] a [] else 0)
    else 0, (hK.hcomp hL).reindex e (fun s => ?_) (fun s => ?_) (fun s t => rfl),
    fun s t h => ?_, fun s c hs => ?_⟩
  · simp [resolve, hhead, htail]
  · simp [cubeDegree, hhead, htail, add_comm]
  · dsimp only at h
    by_cases h₂ : (e s).2 = (e t).2
    · rw [if_pos h₂] at h
      obtain ⟨i, hi, ht⟩ := hmat.1 _ _ fun h0 => h (by rw [h0, map_zero])
      refine ⟨finCongr hc.symm i.succ, (he₁ s i).symm.trans hi, e.injective ?_⟩
      rw [hflip, ← ht, h₂]
    · rw [if_neg h₂] at h
      by_cases h₁ : (e s).1 = (e t).1
      · by_cases h₃ : (!(e s).2 && (e t).2) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₃
          refine ⟨finCongr hc.symm 0, (he₂ s).symm.trans h₃.1, e.injective ?_⟩
          rw [hflip₀, h₁, ← h₃.2]
        · exact absurd (by rw [if_pos h₁, if_neg h₃, map_zero, smul_zero]) h
      · exact absurd (if_neg h₁) h
  · obtain ⟨j, rfl⟩ := (finCongr hc.symm).surjective c
    refine Fin.cases ?_ (fun i hs => ?_) j hs
    · intro hs
      refine ⟨[], a, B, rfl, rfl, (cubeDegree B (bits (e s).1)).negOnePow, ?_⟩
      have h₂ : (e s).2 = false := (he₂ s).trans hs
      dsimp only
      rw [hflip₀, h₂, if_neg (by simp), if_pos rfl]
      congr 1
      refine (congrArg _ (if_pos rfl)).trans ?_
      have hw := whisk_saddle (x := some ℓ) [] (resolve B (bits (e s).1)) [] a []
      rw [hres] at hw
      refine hw.trans ?_
      simp only [resolve, htail, List.nil_append]
      congr
    · obtain ⟨B₁, a', B₂, hB, hcount, ε, hε⟩ := hmat.2 (e s).1 i hs
      refine ⟨.crossing a :: B₁, a', B₂, by rw [hB]; rfl,
        ?_, ε, ?_⟩
      · show crossingCount (Block.crossing a :: B₁) = i.val + 1
        simp [crossingCount, Block.isCrossing, List.countP_cons] at hcount ⊢
        omega
      dsimp only
      rw [hflip, if_pos rfl, hε, map_zsmul]
      congr 1
      refine (whisk_saddle (x := some ℓ) _ [] _ a' _).trans ?_
      simp only [resolve, hhead, htail, List.append_nil, finCongr_apply, Fin.val_cast,
        Fin.val_succ]
      congr 1
      simp [crossingCount, Block.isCrossing, Nat.add_comm, Nat.add_left_comm]

/-- The complex of a word with one more letter. -/
theorem wordComplex_cons {L : Letter m} {w : List (Letter m)}
    (hμ : wordAct Letter.act w (some ℓ) = some μ)
    (hw' : L.act (some μ) = some ν) (hw : wordAct Letter.act (L :: w) (some ℓ) = some ν) :
    wordComplex (L :: w) hw =
      hcompComplex (wordComplex w hμ) ⟨L.complex hw', L.complex_isBounded _⟩ := by
  have hsome : (wordAct Letter.act w (some ℓ)).isSome := Option.isSome_iff_exists.2 ⟨μ, hμ⟩
  obtain rfl : μ = (wordAct Letter.act w (some ℓ)).get hsome := by simp [hμ]
  rfl

/-- **The complex of a composite is a cube of resolutions** up to homotopy. -/
theorem exists_webCube : ∀ {w : List (Letter m)} {μ : Labels m}
      (hw : wordAct Letter.act w (some ℓ) = some μ),
      ∃ (B : List (Block m))
        (K : BoundedHomComplex (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some μ)))
        (mat : (Fin (crossingCount B) → Bool) → (Fin (crossingCount B) → Bool) → Cell m),
        Resolves ℓ w B ∧ Nonempty (HomotopyEquiv (wordComplex w hw).1 K.1) ∧
          IsWebComplex K.1 (fun s => resolve B (bits s)) (fun s => cubeDegree B (bits s)) mat ∧
          IsCubeMatrix ℓ B mat
  | [], μ, hw => by
    obtain rfl := Option.some.inj hw
    have : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    refine ⟨[], identityComplex _, fun _ _ => 0, .nil, ⟨HomotopyEquiv.refl _⟩, ?_,
      fun _ _ h => absurd rfl h, fun _ c => c.elim0⟩
    exact ((isWebComplex_single (u := []) rfl).of_iso ((HomologicalComplex.single _ _ 0).mapIso
      (eqToIso (by rfl)))).reindex (Equiv.equivPUnit.{1, 1} (Fin 0 → Bool))
        (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  | L :: w, ν, hw => by
    have hw' := hw
    rw [wordAct_cons] at hw'
    obtain ⟨μ, hμ⟩ : ∃ μ, wordAct Letter.act w (some ℓ) = some μ := by
      rcases h : wordAct Letter.act w (some ℓ) with _ | μ
      · rw [h] at hw'
        cases L <;> simp [Letter.act] at hw'
      · exact ⟨μ, rfl⟩
    rw [hμ] at hw'
    obtain ⟨B, K, mat, hB, ⟨eK⟩, hK, hmat⟩ := exists_webCube hμ
    suffices H : ∃ (b : Block m)
        (L' : BoundedHomComplex (FoamZero.obj m (some μ)) (FoamZero.obj m (some ν))),
        Resolves ℓ (L :: w) (b :: B) ∧ Nonempty (HomotopyEquiv (L.complex hw') L'.1) ∧
          ∃ mat', IsWebComplex (hcompComplex K L').1
              (fun s : Fin (crossingCount (b :: B)) → Bool => resolve (b :: B) (bits s))
              (fun s => cubeDegree (b :: B) (bits s)) mat' ∧ IsCubeMatrix ℓ (b :: B) mat' by
      obtain ⟨b, L', hb, ⟨eL⟩, mat', h₁, h₂⟩ := H
      have := precomposing_additive (FoamZero.obj m (some ℓ)) (FoamZero.obj m (some μ))
        (FoamZero.obj m (some ν))
      have hadd : ∀ f : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some μ),
          ((precomposing _ _ (FoamZero.obj m (some ν))).obj f).Additive :=
        precomposing_obj_additive _ _ _
      have := hasMapBifunctor_of_isBounded (precomposing _ _ (FoamZero.obj m (some ν)))
        (wordComplex w hμ).2 (L.complex_isBounded hw')
      have := hasMapBifunctor_of_isBounded (precomposing _ _ (FoamZero.obj m (some ν))) K.2 L'.2
      refine ⟨b :: B, hcompComplex K L', mat', hb, ?_, h₁, h₂⟩
      have e := congrArg Subtype.val (wordComplex_cons hμ hw' hw)
      exact ⟨(HomotopyEquiv.ofIso (eqToIso e)).trans
        (HomologicalComplex.mapBifunctorHomotopyEquiv _ (ComplexShape.up ℤ) eK eL)⟩
    have hres : ∀ σ, wordAct Rung.act (resolve B σ) (some ℓ) = some μ := fun σ =>
      (hB.wordAct_resolve σ).trans hμ
    have : HasZeroObject (FoamZero.obj m (some μ) ⟶ FoamZero.obj m (some ν)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    cases L with
    | rung l =>
      have hl : wordAct Rung.act [l] (some μ) = some ν := hw'
      obtain ⟨e⟩ := FurtherTheory.SkewHowe.nonempty_rung_iso l hw'
      refine ⟨.ladder [l], ⟨_, isBounded_single (FoamZero.web [l] 0 hl) 0⟩,
        .ladder hB hμ hw' (by simp) le_rfl (by simp [Letter.step]) hl, ⟨HomotopyEquiv.ofIso e⟩,
        exists_cube_cons_ladder hK hmat (isWebComplex_single hl)⟩
    | crossing a =>
      by_cases h1 : μ a.left = 1 ∧ μ a.right = 1
      · obtain rfl : μ = ν :=
          Option.some.inj ((crossing_act_eq_self h1.1 h1.2).symm.trans hw')
        refine ⟨.crossing a, ⟨_, isBounded_crossingComplex a h1.1 h1.2⟩,
          .crossing hB hμ h1.1 h1.2, (nonempty_crossing_iso a hw' h1.1 h1.2).map .ofIso,
          exists_cube_cons_crossing hres hK hmat (isWebComplex_crossingComplex a h1.1 h1.2)⟩
      · obtain ⟨v, hv, hlen, hnode, ⟨e⟩⟩ := nonempty_crossing_iso_single a hw' fun hb =>
          h1 ⟨hb.2, hb.1⟩
        exact ⟨.ladder v, ⟨_, isBounded_single (FoamZero.web v 0 hv) 0⟩,
          .ladder hB hμ hw' (fun a' ha' => by cases ha'; exact h1) hlen hnode hv,
          ⟨HomotopyEquiv.ofIso e⟩, exists_cube_cons_ladder hK hmat (isWebComplex_single hv)⟩

end FoamCat.Sl2
