/-
Tools to restrict the data of a twisted surgery triangle to one class.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.HookModel
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.CyclicLevels

/-!
# Restricting to one class

When every map of a square, or of a twisted triangle, keeps a colour of the generators, the parts
of the homotopy between different colours may be left out.  Of `P * m` copies indexed modulo
`P * m` those congruent to `i` modulo `P` are `m` copies.  A map of a class and a homotopy read on
its levels are carried along a renaming of the generators with their properties.

## Main definitions

* `KnotFloer.SurgeryFormula.classCopy`: the copies of one residue.
* `KnotFloer.SurgeryFormula.renameMap`: a map over `F₂[U]` on renamed generators.

## Main results

* `KnotFloer.SurgeryFormula.IsNaturalitySquare.exists_keeps_homotopy`,
  `KnotFloer.SurgeryFormula.IsTwistedTriangle.exists_keeps_null`: homotopies that keep the colour.
* `KnotFloer.SurgeryFormula.bijective_homologyMap_hookPart_rename`: renaming keeps bijectivity.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

section Colours

variable {K : Type*}

/-- A composite of counts that keep the colour vanishes between different colours. -/
private theorem convolve_eq_zero_of_keeps {X Y Z : Type*} {u : X → K} {v : Y → K} {w : Z → K}
    {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    (ha : ∀ x y j, a x y j ≠ 0 → v y = u x) (hb : ∀ y z j, b y z j ≠ 0 → w z = v y) {x : X} {z : Z}
    (h : w z ≠ u x) (n : ℤ) : convolve a b x z n = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun i _ => ?_
  by_contra hne
  exact h ((hb y z _ (right_ne_zero_of_mul hne)).trans (ha x y i (left_ne_zero_of_mul hne)))

/-- Leaving out the parts of the second counts between different colours keeps the composites of
one colour. -/
private theorem convolve_keeps_right {X Y Z : Type*} [DecidableEq K] {u : X → K} {v : Y → K}
    {w : Z → K} {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    (ha : ∀ x y j, a x y j ≠ 0 → v y = u x) {x : X} {z : Z} (h : w z = u x) (n : ℤ) :
    convolve a (fun y z j => if w z = v y then b y z j else 0) x z n = convolve a b x z n := by
  refine finsum_congr fun y => Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (a x y i) 0 with h0 | h0
  · simp [h0]
  · simp [h, ha x y i h0]

/-- The same for the first counts. -/
private theorem convolve_keeps_left {X Y Z : Type*} [DecidableEq K] {u : X → K} {v : Y → K}
    {w : Z → K} {a : X → Y → ℤ → ZMod 2} {b : Y → Z → ℤ → ZMod 2}
    (hb : ∀ y z j, b y z j ≠ 0 → w z = v y) {x : X} {z : Z} (h : w z = u x) (n : ℤ) :
    convolve (fun x y j => if v y = u x then a x y j else 0) b x z n = convolve a b x z n := by
  refine finsum_congr fun y => Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (b y z (n - i)) 0 with h0 | h0
  · simp [h0]
  · simp [(hb y z _ h0).symm.trans h]

variable {G G' Q Q' : Type*} {D : Set ℤ} {c : G → G → ℤ → ZMod 2} {d : Q → Q → ℤ → ZMod 2}
  {f : G → Q → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {d' : Q' → Q' → ℤ → ZMod 2}
  {f' : G' → Q' → ℤ → ZMod 2} {g : G → G' → ℤ → ZMod 2} {k : Q → Q' → ℤ → ZMod 2}
  {H : G → Q' → ℤ → ZMod 2} {u : G → K} {v : Q → K} {u' : G' → K} {v' : Q' → K}

/-- **A homotopy that keeps the colour.**  If the other maps of a square keep a colour, so may the
homotopy, by leaving out counts. -/
theorem IsNaturalitySquare.exists_keeps_homotopy (S : IsNaturalitySquare D c d f c' d' f' g k H)
    (hc : ∀ x y j, c x y j ≠ 0 → u y = u x) (hf : ∀ x y j, f x y j ≠ 0 → v y = u x)
    (hd' : ∀ x y j, d' x y j ≠ 0 → v' y = v' x) (hf' : ∀ x y j, f' x y j ≠ 0 → v' y = u' x)
    (hg : ∀ x y j, g x y j ≠ 0 → u' y = u x) (hk : ∀ x y j, k x y j ≠ 0 → v' y = v x) :
    ∃ H', IsNaturalitySquare D c d f c' d' f' g k H' ∧
      ∀ x q j, H' x q j ≠ 0 → H x q j ≠ 0 ∧ v' q = u x := by
  classical
  refine ⟨fun x q j => if v' q = u x then H x q j else 0, ⟨S.neg_source, S.neg_target, ?_,
    S.comm_source, S.comm_target, S.comm_left, S.comm_right, fun x q n hn => ?_⟩,
    fun x q j h => ⟨fun e => h (by simp [e]), by_contra fun e => h (if_neg e)⟩⟩
  · rintro (x | x) (y | y) n hn
    · exact S.neg_square (.inl x) (.inl y) n hn
    · simp only [squareCoeff]
      split_ifs
      exacts [S.neg_square (.inl x) (.inr y) n hn, rfl]
    · rfl
    · exact S.neg_square (.inr x) (.inr y) n hn
  · by_cases h : v' q = u x
    · rw [convolve_keeps_right hc h, convolve_keeps_left hd' h]
      exact S.null x q n hn
    · rw [convolve_eq_zero_of_keeps hg hf' h, convolve_eq_zero_of_keeps hf hk h,
        convolve_eq_zero_of_keeps (v := u) (w := v') hc
          (fun y z j hj => by_contra fun e => hj (if_neg e)) h,
        convolve_eq_zero_of_keeps (v := v') (w := v')
          (fun y z j hj => by_contra fun e => hj (if_neg e)) hd' h]

variable {G₁ G₂ P : Type*} [LinearOrder P] {gE : G₁ ⊕ Q ≃ G₂} {c₁ : G₁ → G₁ → ℤ → ZMod 2}
  {c₂ : G₂ → G₂ → ℤ → ZMod 2} {cQ : Q → Q → ℤ → ZMod 2} {f₁ : G₁ → G₂ → ℤ → ZMod 2}
  {f₂ : G₂ → Q → ℤ → ZMod 2} {Hn : G₁ → Q → ℤ → ZMod 2} {A : G₂ → P} {u₁ : G₁ → K}
  {u₂ : G₂ → K}

/-- **A null homotopy that keeps the colour.**  The same for a twisted triangle. -/
theorem IsTwistedTriangle.exists_keeps_null (T : IsTwistedTriangle D gE c₁ c₂ cQ f₁ f₂ Hn A)
    (hc₁ : ∀ x y j, c₁ x y j ≠ 0 → u₁ y = u₁ x) (hcQ : ∀ x y j, cQ x y j ≠ 0 → v y = v x)
    (hf₁ : ∀ x y j, f₁ x y j ≠ 0 → u₂ y = u₁ x) (hf₂ : ∀ x y j, f₂ x y j ≠ 0 → v y = u₂ x) :
    ∃ Hn', IsTwistedTriangle D gE c₁ c₂ cQ f₁ f₂ Hn' A ∧
      ∀ x q j, Hn' x q j ≠ 0 → v q = u₁ x := by
  classical
  refine ⟨fun x q j => if v q = u₁ x then Hn x q j else 0,
    { T with neg_null := fun x q j hj => ?_, null := fun x q n hn => ?_,
             null_le := fun x q h => ?_ },
    fun x q j h => by_contra fun e => h (if_neg e)⟩
  · split_ifs
    exacts [T.neg_null x q j hj, rfl]
  · by_cases h : v q = u₁ x
    · rw [convolve_keeps_right hc₁ h, convolve_keeps_left hcQ h]
      exact T.null x q n hn
    · rw [convolve_eq_zero_of_keeps hf₁ hf₂ h,
        convolve_eq_zero_of_keeps (v := u₁) (w := v) hc₁
          (fun y z j hj => by_contra fun e => hj (if_neg e)) h,
        convolve_eq_zero_of_keeps (v := v) (w := v)
          (fun y z j hj => by_contra fun e => hj (if_neg e)) hcQ h]
      simp
  · exact T.null_le x q fun e => h (by split_ifs <;> simp [e])

end Colours

section Copies

/-- The copy `u` of the residue `i` modulo `P` among `P * m` copies. -/
def classCopy (P m : ℕ) (i : ℤ) (u : ZMod m) : ZMod (P * m) := ((i + P * u.val : ℤ) : ZMod (P * m))

variable {P m : ℕ} [NeZero m] (i : ℤ)

/-- The copy of a label. -/
theorem classCopy_intCast (k : ℤ) :
    classCopy P m i (k : ZMod m) = ((i + P * k : ℤ) : ZMod (P * m)) := by
  rw [classCopy, ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast, Nat.cast_mul,
    show i + P * k - (i + P * (k % m)) = P * (k - k % m) by ring]
  exact mul_dvd_mul_left _ (Int.dvd_self_sub_emod)

/-- Different copies are different. -/
theorem classCopy_injective (hP : 0 < P) : Function.Injective (classCopy P m i) := fun u v h => by
  rw [classCopy, classCopy, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul,
    show i + (P : ℤ) * v.val - (i + P * u.val) = P * ((v.val : ℤ) - u.val) by ring,
    mul_dvd_mul_iff_left (by exact_mod_cast hP.ne'), ← ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  simpa using h

/-- They are those congruent to the residue. -/
theorem mem_range_classCopy (t : ZMod (P * m)) :
    t ∈ Set.range (classCopy P m i) ↔ (ZMod.cast t : ZMod P) = (i : ZMod P) := by
  have hdvd : P ∣ P * m := dvd_mul_right P m
  constructor
  · rintro ⟨u, rfl⟩
    rw [classCopy, ZMod.cast_intCast hdvd]
    simp
  · intro h
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
    rw [ZMod.cast_intCast hdvd, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨j, hj⟩ := h
    exact ⟨(j : ZMod m), by rw [classCopy_intCast, show i + (P : ℤ) * j = k by linarith]⟩

end Copies

section Rename

variable {X' X'' G : Type*} (e : X' ≃ X'')

/-- A map over `F₂[U]` on renamed generators. -/
def renameMap (f : (X'' →₀ FU) →ₗ[FU] (G →₀ FU)) : (X' →₀ FU) →ₗ[FU] (G →₀ FU) :=
  f ∘ₗ (Finsupp.domLCongr e : _ ≃ₗ[FU] _).toLinearMap

/-- Its values. -/
theorem renameMap_single (f : (X'' →₀ FU) →ₗ[FU] (G →₀ FU)) (x : X') :
    renameMap e f (single x 1) = f (single (e x) 1) := by
  rw [renameMap, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_single]

/-- The differential on renamed generators. -/
def renameDifferential (δ : (X'' →₀ FU) →ₗ[FU] (X'' →₀ FU)) : (X' →₀ FU) →ₗ[FU] (X' →₀ FU) :=
  (Finsupp.domLCongr e : _ ≃ₗ[FU] _).symm.toLinearMap ∘ₗ renameMap e δ

/-- Its entries. -/
theorem renameDifferential_single (δ : (X'' →₀ FU) →ₗ[FU] (X'' →₀ FU)) (x y : X') :
    renameDifferential e δ (single x 1) y = δ (single (e x) 1) (e y) := by
  rw [renameDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe, renameMap_single]
  simp [Finsupp.equivMapDomain_apply]

variable {C : KnotComplex G} {s : ℤ} {f : (X'' →₀ FU) →ₗ[FU] (G →₀ FU)}
  {δ : (X'' →₀ FU) →ₗ[FU] (X'' →₀ FU)}

/-- It has the level of the map. -/
theorem hasLevelLE_renameMap (hf : HasLevelLE f C.alexander s) :
    HasLevelLE (renameMap e f) C.alexander s := fun x v μ hμ => by
  rw [renameMap_single] at hμ
  exact hf _ v μ hμ

/-- It is a chain map. -/
theorem renameMap_comm (hfd : f ∘ₗ δ = C.differential ∘ₗ f) :
    renameMap e f ∘ₗ renameDifferential e δ = C.differential ∘ₗ renameMap e f := by
  refine LinearMap.ext fun u => ?_
  simp only [renameMap, renameDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun hfd _

/-- Its part onto the hook. -/
theorem hookPart_renameMap : hookPart (renameMap e f) C.alexander s =
    hookPart f C.alexander s ∘ₗ (Finsupp.domLCongr e : _ ≃ₗ[ZMod 2] _).toLinearMap :=
  Counts.ext_entries fun x v => by
    rw [hookPart_single, renameMap_single, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.domLCongr_single, hookPart_single]

/-- It is bijective onto the hook with the map. -/
theorem bijective_hookPart_rename (h : Function.Bijective (hookPart f C.alexander s)) :
    Function.Bijective (hookPart (renameMap e f) C.alexander s) := by
  rw [hookPart_renameMap]
  exact h.comp (LinearEquiv.bijective _)

/-- And on the homology of the hook. -/
theorem bijective_homologyMap_hookPart_rename (hf : HasLevelLE f C.alexander s)
    (hfd : f ∘ₗ δ = C.differential ∘ₗ f)
    (h : Function.Bijective
      (homologyMap (hookPart f C.alexander s) (hookPart_comm hf hfd))) :
    Function.Bijective (homologyMap (hookPart (renameMap e f) C.alexander s)
      (hookPart_comm (hasLevelLE_renameMap e hf) (renameMap_comm e hfd))) := by
  set E : (X' →₀ ZMod 2) ≃ₗ[ZMod 2] (X'' →₀ ZMod 2) := Finsupp.domLCongr e
  have hE : E.toLinearMap ∘ₗ constantPart (renameDifferential e δ) =
      constantPart δ ∘ₗ E.toLinearMap := Counts.ext_entries fun x y => by
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E, Finsupp.domLCongr_single,
      constantPart_single]
    simp [Finsupp.equivMapDomain_apply, constantTerms, renameDifferential_single]
  have hE' : E.symm.toLinearMap ∘ₗ constantPart δ =
      constantPart (renameDifferential e δ) ∘ₗ E.symm.toLinearMap := LinearMap.ext fun u => by
    obtain ⟨w, rfl⟩ := E.surjective u
    refine E.injective ?_
    have h₁ := LinearMap.congr_fun hE w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply] at h₁ ⊢
    exact h₁.symm
  have hb : Function.Bijective (homologyMap E.toLinearMap hE) := by
    refine Function.bijective_iff_has_inverse.2 ⟨homologyMap E.symm.toLinearMap hE',
      fun x => ?_, fun x => ?_⟩
    · rw [← LinearMap.comp_apply, ← homologyMap_comp hE hE']
      simp [homologyMap_id]
    · rw [← LinearMap.comp_apply, ← homologyMap_comp hE' hE]
      simp [homologyMap_id]
  have key : homologyMap (hookPart (renameMap e f) C.alexander s)
      (hookPart_comm (hasLevelLE_renameMap e hf) (renameMap_comm e hfd)) =
        homologyMap (hookPart f C.alexander s) (hookPart_comm hf hfd) ∘ₗ
          homologyMap E.toLinearMap hE := by
    rw [← homologyMap_comp]
    congr 1
    exact hookPart_renameMap e
  rw [key]
  exact h.comp hb

/-- The differential of renamed counts on renamed levels. -/
theorem levelDifferential_mapDomain {Y Y' : Type*} [Finite Y] [Finite Y'] {L : Set ℤ}
    (e : Y' ≃ Y) {c : Y → Y → ℤ → ZMod 2} (hc : IsSummable c L) (u : Y' × L →₀ ZMod 2) :
    levelDifferential c L (mapDomain (Prod.map e id) u) =
      mapDomain (Prod.map e id) (levelDifferential (fun x y => c (e x) (e y)) L u) := by
  rw [show levelDifferential c L = levelMap c L from rfl,
    show levelDifferential (fun x y => c (e x) (e y)) L = levelMap (fun x y => c (e x) (e y)) L
      from rfl, levelMap_mapDomain hc]
  refine LinearMap.congr_fun (f := levelMap (fun x => c (e x)) L)
    (g := lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id) ∘ₗ
      levelMap (fun x y => c (e x) (e y)) L) (Counts.ext_entries fun ⟨x, i⟩ ⟨y, j⟩ => ?_) u
  rw [LinearMap.comp_apply, lmapDomain_apply,
    show (y, j) = Prod.map e id (e.symm y, j) by simp,
    Finsupp.mapDomain_apply (e.injective.prodMap Function.injective_id),
    levelMap_single_apply fun x y => hc (e x) y,
    levelMap_single_apply fun x y => hc (e x) (e y)]
  simp

end Rename

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
