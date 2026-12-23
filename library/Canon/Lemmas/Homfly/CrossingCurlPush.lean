/-
The product of the crossing and curl skein of the annulus.
-/
import Canon.Homfly.AnnulusSkein
import Canon.Lemmas.Homfly.CrossingCurlForms
import Canon.Lemmas.Homfly.Annulus.StackIsotopy

/-!
# Stacking in the skein of the crossing and curl relations

Disjoint embeddings carry each crossing and curl relator to one of the same kind, so stacking gives
a bilinear product on `Homfly.CrossingCurlSkein Homfly.Annulus.region`, with the laws that
`Homfly.Annulus.mk_stack_assoc`, `Homfly.Annulus.mk_stack_empty` and
`Homfly.Annulus.mk_stack_comm` give.

## Main results

* `Homfly.IsEmbeddingFamily.mapDomain_mem_skeinRelators`: relators go to relators.
* `Homfly.CrossingCurlSkein.stackMap`: the product, with `stackMap_mk` and its laws.
-/

noncomputable section

namespace Homfly

open Set

variable {R : Type*} [CommRing R]

namespace IsEmbeddingFamily

variable {k : ℕ} {F : Fin k → Set ℂ} {F' : Set ℂ}
  {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A crossing or curl relator in one entry of a tuple is carried to one of the same kind. -/
theorem mapDomain_mem_skeinRelators (hE : IsEmbeddingFamily F F' E) (x v : Rˣ) (z : R)
    (D : ∀ i, ClosedLink (F i)) (i₀ : Fin k)
    {g : Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i₀) ∅ ∅)) →
      Quot (FramedCurves.Isotopic (IsSurfaceTangle F' ∅ ∅))}
    (hg : ∀ T, g (Quot.mk _ T) = Quot.mk _ (hE.push (Function.update D i₀ T)))
    {w : Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i₀) ∅ ∅)) →₀ R}
    (hw : w ∈ skeinRelators (thickening (F i₀)) (IsSurfaceTangle (F i₀) ∅ ∅) x v z) :
    Finsupp.mapDomain g w ∈ skeinRelators (thickening F') (IsSurfaceTangle F' ∅ ∅) x v z := by
  let P : ClosedLink (F i₀) → ClosedLink F' := fun T => hE.push (Function.update D i₀ T)
  have hs : ∀ {φ φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ (D : ∀ i, ClosedLink (F i)) Pic, ShowsPicture φ Pic (D i₀).1 →
        ShowsPicture φ' Pic (pushUnion E fun i => (D i).1)) →
      ∀ {T : ClosedLink (F i₀)} {Pic}, ShowsPicture φ Pic T.1 → ShowsPicture φ' Pic (P T).1 :=
    fun {_ _} h {T Pic} hT => h _ Pic (by rwa [Function.update_self])
  have ha : ∀ {φ φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ D D' : ∀ i, ClosedLink (F i), (∀ j, j ≠ i₀ → D j = D' j) →
        AgreeOff φ (D i₀).1 (D' i₀).1 →
          AgreeOff φ' (pushUnion E fun i => (D i).1) (pushUnion E fun i => (D' i).1)) →
      ∀ {S T : ClosedLink (F i₀)}, AgreeOff φ S.1 T.1 → AgreeOff φ' (P S).1 (P T).1 :=
    fun {_ _} h {S T} hST => h _ _ (fun j hj => by simp [Function.update_of_ne hj])
      (by rwa [Function.update_self, Function.update_self])
  rcases hw with ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, h1, h2, rfl⟩ | ⟨φ, T, T', hφ, hT, hT', h, rfl⟩ <;>
    obtain ⟨φ', hφ', hS, hA⟩ := hE.exists_chart i₀ hφ
  · refine Or.inl ⟨φ', P Tp, P Tm, P Tz, hφ', hs hS hp, hs hS hm, hs hS hz, ha hA h1, ha hA h2, ?_⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hg, P]
  · refine Or.inr ⟨φ', P T, P T', hφ', hs hS hT, hs hS hT', ha hA h, ?_⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hg, P]

end IsEmbeddingFamily

namespace CrossingCurlSkein

open Annulus

variable (x v : Rˣ) (z : R)

/-- The class of the stack of two isotopy classes. -/
def stackClass (a b : Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅))) :
    CrossingCurlSkein region x v z :=
  mk x v z (stack a.out b.out)

/-- The class of a stack depends only on the isotopy classes. -/
theorem stackClass_mk (D₁ D₂ : ClosedLink region) :
    stackClass x v z (Quot.mk _ D₁) (Quot.mk _ D₂) = mk x v z (stack D₁ D₂) := by
  refine mk_congr (isEmbeddingFamily_halves.mk_pushUnion_eq fun i => ?_)
  fin_cases i <;> exact Quot.out_eq _

/-- Stacking on the left with one class, on formal combinations, kills the relators. -/
theorem linearCombination_stackClass_eq_zero
    (a : Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)))
    {w : Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) →₀ R}
    (hw : w ∈ Submodule.span R (skeinRelators (thickening region) _ x v z)) :
    Finsupp.linearCombination R (stackClass x v z a) w = 0 := by
  refine (Submodule.span_le.2 ?_ : Submodule.span R _ ≤
    LinearMap.ker (Finsupp.linearCombination R (stackClass x v z a))) hw
  intro r hr
  let g : Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) →
      Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)) :=
    fun b => Quot.mk _ (stack a.out b.out)
  have hg : ∀ T, g (Quot.mk _ T) =
      Quot.mk _ (isEmbeddingFamily_halves.push (Function.update ![a.out, a.out] 1 T)) := fun T =>
    isEmbeddingFamily_halves.mk_pushUnion_eq fun i => by
      fin_cases i <;> simp [Quot.out_eq]
  have h := isEmbeddingFamily_halves.mapDomain_mem_skeinRelators x v z _ 1 hg hr
  have e : Finsupp.linearCombination R (stackClass x v z a) =
      (proj region x v z).comp (Finsupp.lmapDomain R R g) := Finsupp.lhom_ext fun q c => by
    rw [Finsupp.linearCombination_single, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, proj_single]
    rfl
  rw [SetLike.mem_coe, LinearMap.mem_ker, e, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  exact proj_eq_zero_iff.2 (Submodule.subset_span h)

/-- Stacking is symmetric on classes. -/
theorem stackClass_comm (a b : Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅))) :
    stackClass x v z a b = stackClass x v z b a :=
  mk_congr (mk_stack_comm _ _)

/-- Stacking on the left with one isotopy class. -/
def leftStack (a : Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅))) :
    CrossingCurlSkein region x v z →ₗ[R] CrossingCurlSkein region x v z :=
  Submodule.liftQ _ (Finsupp.linearCombination R (stackClass x v z a))
    fun _ hw => LinearMap.mem_ker.2 (linearCombination_stackClass_eq_zero x v z a hw)

/-- Stacking with one class takes a class to the class of the stack. -/
theorem leftStack_mk (a : Quot (FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅)))
    (D : ClosedLink region) :
    leftStack x v z a (mk x v z D) = stackClass x v z a (Quot.mk _ D) :=
  (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)

/-- Stacking, extended bilinearly to the skein. -/
def stackMap : CrossingCurlSkein region x v z →ₗ[R] CrossingCurlSkein region x v z →ₗ[R]
    CrossingCurlSkein region x v z :=
  Submodule.liftQ _ (Finsupp.linearCombination R (leftStack x v z)) fun w hw => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun c => ?_)
    induction c using induction_mk with
    | zero => simp
    | add c d hc hd => simp [hc, hd]
    | smul r D =>
      have e : (LinearMap.applyₗ (mk x v z D)).comp
          (Finsupp.linearCombination R (leftStack x v z)) =
          Finsupp.linearCombination R (stackClass x v z (Quot.mk _ D)) :=
        Finsupp.lhom_ext fun q t => by
          simp [leftStack_mk, stackClass_comm x v z (Quot.mk _ D) q]
      have h := LinearMap.congr_fun e w
      rw [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        linearCombination_stackClass_eq_zero x v z _ hw] at h
      rw [map_smul, h, smul_zero, LinearMap.zero_apply]

/-- The product of two classes of links is the class of their stack. -/
theorem stackMap_mk (D₁ D₂ : ClosedLink region) :
    stackMap x v z (mk x v z D₁) (mk x v z D₂) = mk x v z (stack D₁ D₂) := by
  have h : stackMap x v z (mk x v z D₁) = leftStack x v z (Quot.mk _ D₁) :=
    (Finsupp.linearCombination_single R 1 _).trans (one_smul R _)
  rw [h, leftStack_mk, stackClass_mk]

variable {x v z}

/-- The product is commutative. -/
theorem stackMap_comm (a b : CrossingCurlSkein region x v z) :
    stackMap x v z a b = stackMap x v z b a := by
  induction a using induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r D =>
    induction b using induction_mk with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul r' E =>
      simp only [map_smul, LinearMap.smul_apply, stackMap_mk, mk_congr (mk_stack_comm D E)]
      exact smul_comm _ _ _

/-- The empty link is a unit of the product. -/
theorem stackMap_empty (a : CrossingCurlSkein region x v z) :
    stackMap x v z (mk x v z (ClosedLink.empty region)) a = a := by
  induction a using induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul r D => rw [map_smul, stackMap_comm, stackMap_mk, mk_congr (mk_stack_empty D)]

/-- The product is associative. -/
theorem stackMap_assoc (a b c : CrossingCurlSkein region x v z) :
    stackMap x v z (stackMap x v z a b) c = stackMap x v z a (stackMap x v z b c) := by
  induction a using induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r D =>
    induction b using induction_mk with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul r' E =>
      induction c using induction_mk with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | smul r'' G =>
        simp only [map_smul, LinearMap.smul_apply, stackMap_mk]
        rw [mk_congr (mk_stack_assoc D E G)]

end CrossingCurlSkein

end Homfly
