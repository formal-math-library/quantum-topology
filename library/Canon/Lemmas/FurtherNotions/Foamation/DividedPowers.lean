/-
Divided powers of E_i and F_i under a 2-functor with the values of the foamation.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.NodeReversalDividedPowers
import Canon.Lemmas.FoamCategories.Sl2.DoubleBlocks
import Canon.Lemmas.FurtherNotions.Foamation.DiagramImages

/-!
# The rungs of divided powers

A divided power is cut out of a word by an idempotent. A 2-functor with the values of the foamation
sends this idempotent to the foam that joins the rungs of the word to one rung and parts it again,
so it sends the divided power to the ladder with this rung.

* `FurtherNotions.Foamation.retract_word`: a divided power is a retract of its word.
* `FurtherNotions.Foamation.matrix_joinFoam`: a rung is a retract of rungs labelled `1`.
* `FurtherNotions.Foamation.exists_rungIso`: the images of the divided powers with a ladder.
* `FurtherNotions.Foamation.isZero_map_dividedPower`: the others go to zero.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2 FurtherTheory
  FurtherTheory.NodeReversal

noncomputable section

variable {m : ℕ}

namespace FoamCat.Sl2

/-- A foam between two shifted ladders as a matrix with one entry. -/
def singleFoam {x y : Option (Labels m)}
    {f g : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y} {s t : ℤ} (c : Cell m)
    (hc : c ∈ cellsDeg x f.1 g.1 (s - t)) :
    ((Mat_.embedding _).obj (Shifted.shift f s) : Foam.obj m x ⟶ Foam.obj m y) ⟶
      (Mat_.embedding _).obj (Shifted.shift g t) :=
  fun _ _ => ⟨cell f g c hc.1,
    mk_mem_grading_deg (k := ℤ) (act := Rung.act) (reg := Gen.reg) (dom := Gen.dom)
      (cod := Gen.cod) (R := relations) Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) (f := f) (g := g) hc.1 hc.2⟩

/-- The shift of the word of a sequence of divided powers. -/
abbrev divShift (s : List (ℤˣ × Fin (m - 1) × ℕ)) : ℤ :=
  (s.map fun t =>
    ((QuantumGroup.glCartan m).d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum

/-- The word of one letter. -/
theorem plainWord_letter (e : ℤˣ) (i : Fin (m - 1)) (r : ℕ) :
    KacMoody.plainWord [(e, i, r)] = List.replicate r ((e, i) : Step m) := by
  simp [KacMoody.plainWord]

end FoamCat.Sl2

namespace FurtherNotions.Foamation

section Retracts

open Idempotents in
/-- The object that an idempotent cuts out is a retract. -/
theorem karoubi_retract {C : Type*} [Category C] {X : C} {p : X ⟶ X} {hp : p ≫ p = p}
    {j : Karoubi.mk X p hp ⟶ (toKaroubi C).obj X} {q : (toKaroubi C).obj X ⟶ Karoubi.mk X p hp}
    (hj : j.f = p) (hq : q.f = p) : j ≫ q = 𝟙 _ ∧ (q ≫ j).f = p :=
  ⟨Karoubi.hom_ext _ _ (by simp [hj, hq, hp]), by simp [hj, hq, hp]⟩

variable {x : List (KacMoody.Letter (Fin (m - 1)))} {lam mu : Fin (m - 1) → ℤ}
  {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu} {s : ℤ} {γ : SlCell m}
  {P : UdotSl.obj m lam ⟶ UdotSl.obj m mu}

/-- The empty diagram from a word to itself is the identity. -/
theorem slMatrix_one_word : SlDiagrams.matrix 1 (UdotSl.word x lam mu hx s).X
    (UdotSl.word x lam mu hx s).X = 𝟙 (UdotSl.word x lam mu hx s).X :=
  (rep_slMatrix_word (one_mem_cells _ _)
    (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self s).symm)).ext
      SkewHowe.rep_id_word fun _ _ => rfl

/-- **A 1-morphism on one word is a retract of this word.** -/
theorem retract_word (hP : P.X = (UdotSl.word x lam mu hx s).X) (hγ : Rep P.p fun _ _ => γ) :
    UdotSl.diagram 1 P (UdotSl.word x lam mu hx s) ≫
        UdotSl.diagram 1 (UdotSl.word x lam mu hx s) P = 𝟙 P ∧
      Rep (UdotSl.diagram 1 (UdotSl.word x lam mu hx s) P ≫
        UdotSl.diagram 1 P (UdotSl.word x lam mu hx s)).f fun _ _ => γ := by
  obtain ⟨X, p, hp⟩ := P
  obtain rfl : X = (UdotSl.word x lam mu hx s).X := hP
  have h₁ : (UdotSl.diagram 1 ⟨_, p, hp⟩ (UdotSl.word x lam mu hx s)).f = p := by
    change p ≫ SlDiagrams.matrix 1 (UdotSl.word x lam mu hx s).X
      (UdotSl.word x lam mu hx s).X ≫ 𝟙 _ = p
    rw [slMatrix_one_word, Category.comp_id, Category.comp_id]
  have h₂ : (UdotSl.diagram 1 (UdotSl.word x lam mu hx s) ⟨_, p, hp⟩).f = p := by
    change 𝟙 _ ≫ SlDiagrams.matrix 1 (UdotSl.word x lam mu hx s).X
      (UdotSl.word x lam mu hx s).X ≫ p = p
    rw [slMatrix_one_word, Category.id_comp, Category.id_comp]
  obtain ⟨e₁, e₂⟩ := karoubi_retract h₁ h₂
  have key : ∀ A, A = p → Rep A fun _ _ => γ := by
    rintro _ rfl
    exact hγ
  exact ⟨e₁, key _ e₂⟩

variable (l : List (ℤˣ × Fin (m - 1) × ℕ)) (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) l = mu)
  (t : ℤ)

/-- The idempotent of a sequence of divided powers is represented by its diagram. -/
theorem rep_dividedPower_p : Rep (UdotSl.dividedPower l lam mu hw).p fun _ _ =>
    KacMoody.seqIdem ℤ (slRoot m) lam l [] :=
  fun _ _ => ⟨KacMoody.seqIdem_mem_cells lam l [], rfl⟩

/-- The idempotent of a shifted sequence of divided powers is represented by its diagram. -/
theorem rep_shift_dividedPower_p :
    Rep ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower l lam mu hw)).p fun _ _ =>
      KacMoody.seqIdem ℤ (slRoot m) lam l [] :=
  fun _ _ => ⟨KacMoody.seqIdem_mem_cells lam l [], rfl⟩

/-- The word of a shifted sequence of divided powers. -/
theorem shift_dividedPower_X {u : ℤ} (hu : divShift l + t = u) :
    ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower l lam mu hw)).X =
      (UdotSl.word (KacMoody.plainWord l) lam mu ((KacMoody.wordAct_plainWord _ _ lam).trans hw)
        u).X :=
  congrArg (wordSum (KacMoody.plainWord l) lam mu ((KacMoody.wordAct_plainWord _ _ lam).trans hw))
    hu

end Retracts

section Rungs

variable {y : Option (Labels m)}

/-- The rungs labelled `1` that a rung joins. -/
abbrev thinRungs (l : Rung m) : List (Rung m) := List.replicate l.label (.single l.step)

/-- They act on labels as the rung does. -/
theorem wordAct_thinRungs (l : Rung m) (x : Option (Labels m)) :
    wordAct Rung.act (thinRungs l) x = wordAct Rung.act [l] x := by
  cases l with
  | single a => rfl
  | double a => exact wordAct_single_single a x

/-- The foam that parts a rung into rungs labelled `1`: the parting of the two rungs and a dot on
one of them, with a sign. -/
def partFoam (y : Option (Labels m)) : Rung m → Cell m
  | .single _ => 1
  | .double a =>
    -(a.1 : ℤ) • (foamCell y [] (.split a) [] * foamCell y [] (.rungDot a) [.single a])

/-- The foam that joins the rungs labelled `1` has the degree of the shift. -/
theorem joinFoam_mem (l : Rung m) :
    joinFoam y l ∈ cellsDeg y (thinRungs l) [l] (l.label * (1 - l.label) / 2) := by
  cases l with
  | single a => exact cellsDeg_of_eq (one_mem_cellsDeg y [.single a]) (by norm_num [Rung.label])
  | double a =>
    have h : foamCell y [] (.merge a) [] ∈ cellsDeg y [.single a, .single a] [.double a] (-1) :=
      foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
    exact cellsDeg_of_eq h (by norm_num [Rung.label])

/-- The foam that parts them has the opposite degree. -/
theorem partFoam_mem (l : Rung m) :
    partFoam y l ∈ cellsDeg y [l] (thinRungs l) (-(l.label * (1 - l.label) / 2)) := by
  cases l with
  | single a => exact cellsDeg_of_eq (one_mem_cellsDeg y [.single a]) (by norm_num [Rung.label])
  | double a =>
    have hS : foamCell y [] (.split a) [] ∈ cellsDeg y [.double a] [.single a, .single a] (-1) :=
      foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
    have hD : foamCell y [] (.rungDot a) [.single a] ∈
        cellsDeg y [.single a, .single a] [.single a, .single a] 2 :=
      foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
    exact cellsDeg_of_eq (Submodule.smul_mem _ _ (mul_mem_cellsDeg hS hD)) (by norm_num [Rung.label])

/-- Parting a rung and joining it again is the identity. -/
theorem partFoam_mul_joinFoam (l : Rung m) :
    partFoam y l * joinFoam y l - 1 ∈ foamIdeal y [l] [l] := by
  cases l with
  | single a =>
    rw [partFoam, joinFoam, one_mul, sub_self]
    exact zero_mem _
  | double a =>
    have h := Submodule.smul_mem _ (-(a.1 : ℤ)) (split_dotLeft_merge (x := y) a)
    rwa [smul_add, smul_smul, neg_mul, Int.units_coe_mul_self, neg_one_smul, ← sub_eq_add_neg,
      ← smul_mul_assoc] at h

/-- Joining rungs and parting them again is the image of the idempotent of the divided power through
Rouquier's 2-category. -/
theorem joinFoam_mul_partFoam (l : Rung m) (lam : Fin (m - 1) → ℤ) :
    joinFoam y l * partFoam y l -
        uFoamImage y (KacMoody.seqIdem ℤ (slRoot m) lam [(l.step.1, l.step.2, l.label)] []) ∈
      foamIdeal y (thinRungs l) (thinRungs l) := by
  cases l with
  | single a =>
    have h : KacMoody.seqIdem ℤ (slRoot m) lam [(a.1, a.2, 1)] [] = (1 : UCell m) :=
      seqIdem_single lam a.1 a.2
    rw [partFoam, joinFoam, one_mul, Rung.step, Rung.label, h, map_one, sub_self]
    exact zero_mem _
  | double a =>
    have h : KacMoody.seqIdem ℤ (slRoot m) lam [(a.1, a.2, 2)] [] =
        (KacMoody.blockIdem ℤ (slRoot m) lam a.1 a.2 2 [] [] : UCell m) := mul_one _
    refine (congrArg (· ∈ foamIdeal y [.single a, .single a] [.single a, .single a]) ?_).mpr
      (neg_mem (uFoamImage_blockIdem_two (x := y) lam a.1 a.2))
    rw [partFoam, joinFoam, Rung.step, Rung.label, h, mergeSplit, mul_smul_comm, neg_smul,
      mul_assoc]
    abel

end Rungs

section Matrices

variable {a b : Foam m} {u v w : List (Rung m)} {r s t : ℤ} {c d : Cell m}

/-- A foam of the degree of the shifts represents its matrix between two ladders. -/
theorem rep_matrix_ladderSum (hc : c ∈ cellsDeg (Foam.labelsOf a) u v (s - t)) :
    Rep (Foam.matrix c (Foam.ladderSum a b u s) (Foam.ladderSum a b v t)) fun _ _ => c := by
  refine rep_matrix fun p q => ?_
  have key : ∀ f g : (FormalSums.as (C := Shifted (FoamDiagrams m)) a).as ⟶
      (FormalSums.as (C := Shifted (FoamDiagrams m)) b).as, f.1 = u → g.1 = v →
      ∃ hc, cell f g c hc ∈ Grading.deg f g (s - t) := by
    rintro f g rfl rfl
    exact ⟨hc.1, mk_mem_grading_deg (k := ℤ) (act := Rung.act) (reg := Gen.reg) (dom := Gen.dom)
      (cod := Gen.cod) (R := relations) Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) (f := f) (g := g) hc.1 hc.2⟩
  rw [((ladderSum_spec _ _).2.1 p).2.1, ((ladderSum_spec _ _).2.1 q).2.1]
  exact key _ _ ((ladderSum_spec _ _).2.1 p).1 ((ladderSum_spec _ _).2.1 q).1

/-- The matrices of foams between ladders with equal ends compose. -/
theorem rep_matrix_comp (hc : c ∈ cellsDeg (Foam.labelsOf a) u v (r - s))
    (hd : d ∈ cellsDeg (Foam.labelsOf a) v w (s - t))
    (h : wordAct Rung.act v (Foam.labelsOf a) = wordAct Rung.act u (Foam.labelsOf a)) :
    Rep (Foam.matrix c (Foam.ladderSum a b u r) (Foam.ladderSum a b v s) ≫
      Foam.matrix d (Foam.ladderSum a b v s) (Foam.ladderSum a b w t)) fun _ _ => c * d :=
  rep_comp_const (rep_matrix_ladderSum hc) (rep_matrix_ladderSum hd) inferInstance fun p _ =>
    (ladderSum_spec v s).2.2 (h ▸ ((ladderSum_spec u r).2.1 p).2.2)

/-- **A rung is the image of the idempotent that joins rungs and parts them again.** -/
theorem matrix_joinFoam {l : Rung m} {ρ : Cell m} (hu : u = thinRungs l)
    (hst : s - t = l.label * (1 - l.label) / 2)
    (hρ : joinFoam (Foam.labelsOf a) l * partFoam (Foam.labelsOf a) l - ρ ∈
      foamIdeal (Foam.labelsOf a) u u) :
    Foam.matrix (partFoam (Foam.labelsOf a) l) (Foam.ladderSum a b [l] t) (Foam.ladderSum a b u s) ≫
        Foam.matrix (joinFoam (Foam.labelsOf a) l) (Foam.ladderSum a b u s)
          (Foam.ladderSum a b [l] t) = 𝟙 _ ∧
      Foam.matrix (joinFoam (Foam.labelsOf a) l) (Foam.ladderSum a b u s)
          (Foam.ladderSum a b [l] t) ≫
        Foam.matrix (partFoam (Foam.labelsOf a) l) (Foam.ladderSum a b [l] t)
          (Foam.ladderSum a b u s) = Foam.matrix ρ _ _ := by
  subst hu
  have hj : joinFoam (Foam.labelsOf a) l ∈ cellsDeg (Foam.labelsOf a) (thinRungs l) [l] (s - t) :=
    cellsDeg_of_eq (joinFoam_mem l) hst.symm
  have hp : partFoam (Foam.labelsOf a) l ∈ cellsDeg (Foam.labelsOf a) [l] (thinRungs l) (t - s) :=
    cellsDeg_of_eq (partFoam_mem l) (by rw [← hst, neg_sub])
  have h₁ := rep_matrix_comp (b := b) hp hj (wordAct_thinRungs l _)
  have h₂ := rep_matrix_comp (b := b) hj hp (wordAct_thinRungs l _).symm
  constructor
  · refine (h₁.of_sub_mem (ρ' := fun _ _ => 1) (fun p q => ?_) fun p q => ?_).ext
      (rep_const_of_subsingleton (rep_id _)) fun _ _ => rfl
    · rw [((ladderSum_spec _ _).2.1 p).1, ((ladderSum_spec _ _).2.1 q).1]
      exact partFoam_mul_joinFoam l
    · rw [((ladderSum_spec _ _).2.1 p).1, ((ladderSum_spec _ _).2.1 q).1]
      exact one_mem_cells _ _
  · refine rep_const_ext_matrix h₂ (fun p q => ?_) fun p q => ?_ <;>
      rw [((ladderSum_spec _ _).2.1 p).1, ((ladderSum_spec _ _).2.1 q).1]
    · exact hρ
    · have h := sub_mem (mul_mem_cells hj.1 hp.1) (ideal_le_cells _ _ _ hρ)
      rwa [sub_sub_cancel] at h

end Matrices

section Images

/-- A retract whose idempotent goes to one with the image `M` is isomorphic to `M`. -/
theorem exists_iso_of_retract {C : Type*} [Category C] {X W L M : C} {j : X ⟶ W} {q : W ⟶ X}
    (h : j ≫ q = 𝟙 X) (e : W ≅ L) {d : L ⟶ M} {c : M ⟶ L} (hc : c ≫ d = 𝟙 M)
    (hd : d ≫ c = e.inv ≫ (q ≫ j) ≫ e.hom) : ∃ κ : X ≅ M, e.inv ≫ q ≫ κ.hom = d := by
  have hd' : e.inv ≫ q ≫ j ≫ e.hom ≫ d = d := by
    simpa [hc] using (congrArg (· ≫ d) hd).symm
  exact ⟨{
    hom := j ≫ e.hom ≫ d
    inv := c ≫ e.inv ≫ q
    hom_inv_id := by simp [reassoc_of% hd, h]
    inv_hom_id := by simp [hd', hc] }, hd'⟩

variable {front : Bool} {N : ℕ}

variable {lam mu : Fin (m - 1) → ℤ} {e : ℤˣ} {i : Fin (m - 1)} {l : Rung m}

/-- The ladder of the word of a divided power. -/
theorem ladderOf_plainWord (hl : l.step = (e, nodeFrom front i)) :
    ladderOf front (KacMoody.plainWord [(e, i, l.label)]) = thinRungs l := by
  simp [plainWord_letter, hl]

/-- The foam of the idempotent of a divided power joins the rungs and parts them again. -/
theorem joinFoam_mul_partFoam_sub_mem {y : Option (Labels m)}
    (hy : y = ofWeight N (weightFrom front lam)) (hl : l.step = (e, nodeFrom front i)) :
    joinFoam y l * partFoam y l -
        diagramFoam front y (KacMoody.seqIdem ℤ (slRoot m) lam [(e, i, l.label)] []) ∈
      foamIdeal y (ladderOf front (KacMoody.plainWord [(e, i, l.label)]))
        (ladderOf front (KacMoody.plainWord [(e, i, l.label)])) := by
  have h₁ := diagramFoam_sub_mem (front := front) (N := N) (.inr hy)
    (KacMoody.seqIdem_mem_cells (k := ℤ) (α := slRoot m) lam [(e, i, l.label)] [])
  have h₂ := joinFoam_mul_partFoam (y := y) l (weightFrom front lam)
  have hr : reference front y (KacMoody.seqIdem ℤ (slRoot m) lam [(e, i, l.label)] []) =
      uFoamImage y (KacMoody.seqIdem ℤ (slRoot m) (weightFrom front lam)
        [(e, nodeFrom front i, l.label)] []) := by
    cases front
    exacts [rfl, congrArg (uFoamImage _) (uReverse_seqIdem lam i e l.label)]
  rw [Int.units_mul_self, Units.val_one, one_smul, hr] at h₁
  rw [← ladderOf_plainWord hl, hl] at h₂
  simpa using add_mem h₂ h₁

/-- **A divided power goes to the ladder with one rung**, and the projection to it to the foam that
joins the rungs labelled `1`. -/
theorem exists_rungIso {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)} (h : HasFoamationValues front N Φ)
    {ι : WordImages front Φ} (hι : ι.IsCoherent N) (hl : l.step = (e, nodeFrom front i))
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, l.label)] = mu) (t : ℤ) :
    ∃ κ : Φ.map ((UdotSl.shift lam mu t).obj (UdotSl.dividedPower [(e, i, l.label)] lam mu hw)) ≅
        Foam.ladderSum _ _ [l] t,
      (ι (KacMoody.plainWord [(e, i, l.label)]) lam mu
          ((KacMoody.wordAct_plainWord _ _ lam).trans hw)
          (t + l.label * (1 - l.label) / 2)).inv ≫ Φ.map₂ (UdotSl.diagram 1 _ _) ≫ κ.hom =
        Foam.matrix (joinFoam (ofWeight N (weightFrom front lam)) l) _ _ := by
  have hx : Foam.labelsOf (Φ.obj (UdotSl.obj m lam)) = ofWeight N (weightFrom front lam) :=
    congrArg Foam.labelsOf (h.obj_eq lam)
  obtain ⟨h₁, h₂⟩ := retract_word (shift_dividedPower_X [(e, i, l.label)] hw t
    (u := t + l.label * (1 - l.label) / 2) (by simp [divShift, glCartan_d, add_comm]))
    (rep_shift_dividedPower_p _ hw t)
  have h₃ := map₂_eq_matrix h hι h₂
  rw [← hx] at h₃ ⊢
  obtain ⟨hc, hd⟩ := matrix_joinFoam (b := Φ.obj (UdotSl.obj m mu)) (t := t)
    (ladderOf_plainWord hl) (add_sub_cancel_left t _) (joinFoam_mul_partFoam_sub_mem hx hl)
  refine exists_iso_of_retract ((Φ.map₂_comp _ _).symm.trans ((congrArg Φ.map₂ h₁).trans
    (Φ.map₂_id _))) _ hc (hd.trans ?_)
  rw [← h₃, Φ.map₂_comp]

/-- **Higher divided powers go to zero**, as three rungs in one direction leave the labels. -/
theorem isZero_map_dividedPower {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    (h : HasFoamationValues front N Φ) (e : ℤˣ) (i : Fin (m - 1)) {r : ℕ} (hr : 3 ≤ r)
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, r)] = mu) :
    Limits.IsZero (Φ.map (UdotSl.dividedPower [(e, i, r)] lam mu hw)) := by
  obtain ⟨ι, -⟩ := h.images
  have h₁ := (retract_word (P := UdotSl.dividedPower [(e, i, r)] lam mu hw)
    (x := KacMoody.plainWord [(e, i, r)]) (hx := (KacMoody.wordAct_plainWord _ _ lam).trans hw)
    (s := divShift [(e, i, r)]) rfl (rep_dividedPower_p _ hw)).1
  have h₂ : IsEmpty (imageLadder front Φ (KacMoody.plainWord [(e, i, r)]) lam mu
      (divShift [(e, i, r)])).ι := by
    refine ⟨fun p => ?_⟩
    obtain ⟨hp, hb⟩ := ((ladderSum_spec _ _).2.1 p).2.2
    refine hb (hp.symm.trans ?_)
    rcases Foam.labelsOf (Φ.obj (UdotSl.obj m lam)) with _ | ℓ
    · exact wordAct_none _
    · have := wordAct_replicate_eq_none ℓ (e, nodeFrom front i) r hr
      simpa [plainWord_letter] using this
  have h₃ : 𝟙 (imageLadder front Φ (KacMoody.plainWord [(e, i, r)]) lam mu
      (divShift [(e, i, r)])) = 0 := by
    funext p
    exact h₂.elim p
  have h₄ := ((Limits.IsZero.iff_id_eq_zero _).2 h₃).of_iso (ι _ lam mu
    ((KacMoody.wordAct_plainWord _ _ lam).trans hw) _)
  rw [Limits.IsZero.iff_id_eq_zero, ← Φ.map₂_id, ← h₁, Φ.map₂_comp, h₄.eq_zero_of_tgt (Φ.map₂ _),
    Limits.zero_comp]

end Images

end FurtherNotions.Foamation
