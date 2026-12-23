/-
Multiples by vector spaces of an object with scalar endomorphisms.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Products

/-!
# Multiples of an object with scalar endomorphisms

Let the vector spaces act on a finite semisimple category, and let `g` be a simple object with
scalar endomorphisms only.  The multiples of `g` by finite-dimensional spaces have the morphisms of
these spaces, and each compact object without other simple subobjects is such a multiple.

## Main results

* `FurtherProofs.WittPowers.bijective_actionHomRight_of_scalar`: the morphisms.
* `FurtherProofs.WittPowers.exists_iso_multiple`: the objects.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

namespace FurtherProofs.WittPowers

open Canon

universe w

variable {k : Type w} [Field k]

/-- A compact vector space is a finite sum of lines. -/
private theorem exists_sum_comp_eq_id (V : ModuleCat.{w} k) [IsFinitelyPresentable.{w} V] :
    ∃ (n : ℕ) (p : Fin n → (V ⟶ 𝟙_ (ModuleCat.{w} k))) (q : Fin n → (𝟙_ (ModuleCat.{w} k) ⟶ V)),
      ∑ i, p i ≫ q i = 𝟙 V := by
  have := VectorSpaces.finite_of_isFinitelyPresentable V
  let b := Module.finBasis k V
  refine ⟨_, fun i => ModuleCat.ofHom (b.coord i),
    fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton k V (b i)), ?_⟩
  ext v
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact b.sum_repr v

/-- A morphism between finite sums of one object is the sum of its entries. -/
private theorem eq_sum_entries {C : Type*} [Category* C] [Preadditive C] {V W Z : C} {n m : ℕ}
    {p : Fin n → (V ⟶ Z)} {q : Fin n → (Z ⟶ V)} {r : Fin m → (W ⟶ Z)} {s : Fin m → (Z ⟶ W)}
    (hpq : ∑ i, p i ≫ q i = 𝟙 V) (hrs : ∑ j, r j ≫ s j = 𝟙 W) (f : V ⟶ W) :
    f = ∑ i, ∑ j, p i ≫ (q i ≫ f ≫ r j) ≫ s j := by
  conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← hpq, ← hrs]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  exact Finset.sum_comm

variable {M : Type (w + 1)} [Category.{w} M] [Abelian M] [Linear k M]

/-- A linear functor on the vector spaces is fully faithful on the compact ones if its value at the
line has scalar endomorphisms only. -/
private theorem bijective_map_of_scalar (F : ModuleCat.{w} k ⥤ M) [F.Additive] [F.Linear k]
    (h0 : 𝟙 (F.obj (𝟙_ (ModuleCat.{w} k))) ≠ 0)
    (h1 : ∀ f : F.obj (𝟙_ (ModuleCat.{w} k)) ⟶ F.obj (𝟙_ (ModuleCat.{w} k)), ∃ a : k, a • 𝟙 _ = f)
    (V W : ModuleCat.{w} k) [IsFinitelyPresentable.{w} V] [IsFinitelyPresentable.{w} W] :
    Function.Bijective fun f : V ⟶ W => F.map f := by
  obtain ⟨n, p, q, hpq⟩ := exists_sum_comp_eq_id V
  obtain ⟨m, r, s, hrs⟩ := exists_sum_comp_eq_id W
  refine ⟨(injective_iff_map_eq_zero F.mapAddHom).2 fun f hf => ?_, fun h => ?_⟩
  · rw [eq_sum_entries hpq hrs f]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨a, ha⟩ : ∃ a : k, a • 𝟙 (𝟙_ (ModuleCat.{w} k)) = q i ≫ f ≫ r j :=
      ⟨(q i ≫ f ≫ r j).hom (1 : k), by ext; simp⟩
    have h3 : a • 𝟙 (F.obj (𝟙_ (ModuleCat.{w} k))) = 0 := by
      rw [← F.map_id, ← F.map_smul, ha, F.map_comp, F.map_comp, show F.map f = 0 from hf,
        zero_comp, comp_zero]
    rw [← ha, (smul_eq_zero.1 h3).resolve_right h0, zero_smul, zero_comp, comp_zero]
  · choose a ha using fun i j => h1 (F.map (q i) ≫ h ≫ F.map (r j))
    refine ⟨∑ i, ∑ j, a i j • p i ≫ s j, ?_⟩
    have h2 : ∀ {X : ModuleCat.{w} k} {l : ℕ} {p : Fin l → (X ⟶ 𝟙_ (ModuleCat.{w} k))}
        {q : Fin l → (𝟙_ (ModuleCat.{w} k) ⟶ X)}, ∑ i, p i ≫ q i = 𝟙 X →
          ∑ i, F.map (p i) ≫ F.map (q i) = 𝟙 (F.obj X) := fun h => by
      simp_rw [← F.map_comp, ← F.map_sum, h, F.map_id]
    refine Eq.trans ?_ (eq_sum_entries (h2 hpq) (h2 hrs) h).symm
    simp_rw [← ha, Functor.map_sum, Functor.map_smul, Functor.map_comp, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp]

variable [MonoidalRightAction (ModuleCat.{w} k) M]
  (hM : ∀ m : M, IsCocontinuousLinear k (MonoidalRightAction.actionLeft (ModuleCat.{w} k) m))
  {g : M} (hg : Simple g) (hend : ∀ f : g ⟶ g, ∃ a : k, a • 𝟙 g = f)

include hM

include hg hend in
/-- Morphisms between finite multiples of an object with scalar endomorphisms are linear maps. -/
theorem bijective_actionHomRight_of_scalar {V W : ModuleCat.{w} k}
    (hV : IsFinitelyPresentable.{w} V) (hW : IsFinitelyPresentable.{w} W) :
    Function.Bijective fun f : V ⟶ W => g ⊴ᵣ f := by
  let F := MonoidalRightAction.actionLeft (ModuleCat.{w} k) g
  have : F.Additive := (hM g).additive
  have : F.Linear k := (hM g).linear
  let e : F.obj (𝟙_ (ModuleCat.{w} k)) ≅ g := actionUnitIso g
  refine bijective_map_of_scalar F (fun h => id_nonzero g ?_) (fun f => ?_) V W
  · rw [← e.inv_hom_id, ← Category.id_comp e.hom, h, zero_comp, comp_zero]
  · obtain ⟨a, ha⟩ := hend (e.inv ≫ f ≫ e.hom)
    refine ⟨a, ?_⟩
    rw [← cancel_mono e.hom, ← cancel_epi e.inv, ← ha]
    simp

/-- A compact object all of whose simple subobjects are `g` is a multiple of `g`. -/
theorem exists_iso_multiple [IsIndFiniteSemisimple k M] {X : M} (hX : IsFinitelyPresentable.{w} X)
    (h : ∀ S : M, Simple S → (∃ f : S ⟶ X, f ≠ 0) → Nonempty (S ≅ g)) :
    ∃ V : ModuleCat.{w} k, Nonempty (X ≅ g ⊙ᵣ V) := by
  classical
  obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
    (IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k X).1 hX
  have h1 : ∀ i, Nonempty (f i ≅ g) := fun i => h _ (hf i) ⟨c.inj i ≫ a.hom, fun h0 => by
    have := hf i
    refine id_nonzero (f i) ?_
    rw [← inj_cofanProj_self hc i, ← Category.comp_id (c.inj i), ← a.hom_inv_id,
      reassoc_of% h0, zero_comp, zero_comp]⟩
  have := (hM g).preservesColimits
  have := IsIndFiniteSemisimple.hasColimits k (M := M)
  exact ⟨∐ fun _ : ι => 𝟙_ (ModuleCat.{w} k), ⟨a.symm ≪≫
    hc.coconePointUniqueUpToIso (coproductIsCoproduct f) ≪≫
      Sigma.mapIso (fun i => (h1 i).some ≪≫ (actionUnitIso g).symm) ≪≫
        (PreservesCoproduct.iso (MonoidalRightAction.actionLeft (ModuleCat.{w} k) g) _).symm⟩⟩

end FurtherProofs.WittPowers
