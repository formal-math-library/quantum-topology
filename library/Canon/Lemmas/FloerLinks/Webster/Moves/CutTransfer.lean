/-
Exactness of cut resolutions after tensoring, and tensoring with projective factors.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CutResolution
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransitive

/-!
# Cut resolutions tensored with a module

Two cut resolutions of the same graded right module are exact below the cut after tensoring with
a left module together. Tensoring with a projective factor keeps exact sequences, projective
modules and the vanishing of higher `Tor`.

## Main definitions

* `FloerLinks.Webster.RightCutResolution.IsExactBelow`: exactness below the cut after
  tensoring.

## Main results

* `FloerLinks.Webster.RightCutResolution.IsExactBelow.transfer`: it does not depend on the
  resolution.
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

section Projective

variable {A : Type u} [Ring A]

/-- Tensoring with a projective left module keeps exact sequences. -/
theorem exact_map_projective_right {M M' M'' : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup M''] [Module Aᵐᵒᵖ M''] {N : Type u}
    [AddCommGroup N] [Module A N] [Module.Projective A N] {f : M →ₗ[Aᵐᵒᵖ] M'}
    {g : M' →ₗ[Aᵐᵒᵖ] M''} (h : Function.Exact f g) :
    Function.Exact (map f (LinearMap.id : N →ₗ[A] N)) (map g LinearMap.id) := by
  have hr : Function.Exact f g.rangeRestrict := fun x => by
    rw [← h x, Subtype.ext_iff]
    rfl
  intro z
  rw [← exact_map_left hr g.surjective_rangeRestrict z,
    show map g (LinearMap.id : N →ₗ[A] N) z = map (LinearMap.range g).subtype LinearMap.id
      (map g.rangeRestrict LinearMap.id z) by rw [map_map]; rfl,
    map_eq_zero_iff _ (injective_map_of_projective_right (LinearMap.range g).injective_subtype)]

variable {B : Type u} [Ring B] {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] {X : Type u}
  [AddCommGroup X] [Module A X] [Module Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X]

attribute [local instance] tensorLeftModule tensorRightModule

/-- `M ⊗ X` is projective on the right if `M` and `X` are. -/
theorem projective_tensor_right [Module.Projective Aᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ X] :
    Module.Projective Bᵐᵒᵖ (BalancedTensorProduct A M X) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective Aᵐᵒᵖ M)
  let toSum : BalancedTensorProduct A M X →ₗ[Bᵐᵒᵖ] (M →₀ X) :=
    { toFun := fun z => freeLeft A X M (map s LinearMap.id z)
      map_add' := fun y z => by simp only [map_add]
      map_smul' := fun b z => DFunLike.congr_fun (addHom_ext
        (φ := ((freeLeft A X M).comp (map s LinearMap.id)).comp (rightAction b))
        (ψ := (DistribSMul.toAddMonoidHom (M →₀ X) b).comp
          ((freeLeft A X M).comp (map s LinearMap.id))) fun m x => by
            show freeLeft A X M (tmulHom A _ X (s m) (b • x)) =
              b • freeLeft A X M (tmulHom A _ X (s m) x)
            induction s m using Finsupp.induction_linear with
            | zero => simp
            | add c c' hc hc' => simp_all
            | single j r => simp [freeLeft, smul_comm]) z }
  let ofSum : (M →₀ X) →ₗ[Bᵐᵒᵖ] BalancedTensorProduct A M X :=
    Finsupp.lsum ℕ fun j =>
      { toFun := fun x => tmulHom A M X j x
        map_add' := fun x y => by simp
        map_smul' := fun b x => rfl }
  classical
  have : Module.Projective Bᵐᵒᵖ (M →₀ X) :=
    Module.Projective.of_equiv (finsuppLequivDFinsupp Bᵐᵒᵖ).symm
  refine Module.Projective.of_split toSum ofSum (LinearMap.ext fun z => ?_)
  refine DFunLike.congr_fun (addHom_ext (φ := (ofSum ∘ₗ toSum).toAddMonoidHom)
    (ψ := AddMonoidHom.id (BalancedTensorProduct A M X)) fun m x => ?_) z
  have key : ∀ c : M →₀ Aᵐᵒᵖ, ofSum (freeLeft A X M (tmulHom A _ X c x)) =
      tmulHom A M X (cover Aᵐᵒᵖ M c) x := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
    | single j r =>
      simp [freeLeft, ofSum]
      show tmulHom A M X j (r.unop • x) = tmulHom A M X (r • j) x
      rw [← tmulHom_balanced, op_unop]
  show ofSum (freeLeft A X M (tmulHom A _ X (s m) x)) = tmulHom A M X m x
  rw [key, show cover Aᵐᵒᵖ M (s m) = m from LinearMap.congr_fun hs m]

/-- A bimodule tensored with a projective module has the vanishing of the bimodule. -/
theorem TorVanishes.tensor_projective {n : ℕ} {N : Type u} [AddCommGroup N] [Module B N]
    [Module.Projective B N] (h : TorVanishes A M n X) :
    TorVanishes A M n (BalancedTensorProduct B X N) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective B N)
  refine (torVanishes_tensor_free (ι := N) h).of_retract_right (mapLeftLinear s)
    (mapLeftLinear (cover B N)) (LinearMap.ext fun z => ?_)
  show map LinearMap.id (cover B N) (map LinearMap.id s z) = z
  rw [map_map, LinearMap.id_comp, hs, map_id]

end Projective

/-- Maps of the first factor compose. -/
theorem map_id_map_id {A : Type u} [Ring A] {M M' M'' H : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup M''] [Module Aᵐᵒᵖ M''] [AddCommGroup H]
    [Module A H] (g : M' →ₗ[Aᵐᵒᵖ] M'') {f : M →ₗ[Aᵐᵒᵖ] M'} (z : BalancedTensorProduct A M H) :
    map g (LinearMap.id : H →ₗ[A] H) (map f LinearMap.id z) = map (g ∘ₗ f) LinearMap.id z := by
  rw [map_map, LinearMap.id_comp]

namespace RightCutResolution

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {N : RightGradedModuleCat 𝒜 ℤ} {t : ℕ}

/-- Tensored with `H`, the resolution is exact below the cut. -/
def IsExactBelow (R : RightCutResolution N t) (H : Type u) [AddCommGroup H] [Module A H] : Prop :=
  (0 < t → Function.Surjective (map (R.d 0).1 (LinearMap.id : H →ₗ[A] H))) ∧
    ∀ q, q + 1 < t → Function.Exact (map (R.d (q + 1)).1 (LinearMap.id : H →ₗ[A] H))
      (map (R.d q).1 LinearMap.id)

variable [GradedAlgebra 𝒜] {R R' : RightCutResolution N t} {H : Type u} [AddCommGroup H]
  [Module A H]

/-- **Exactness below the cut does not depend on the resolution.** -/
theorem IsExactBelow.transfer (h : R.IsExactBelow H) : R'.IsExactBelow H := by
  obtain ⟨F, hF⟩ := exists_lift R R' (𝟙 N)
  obtain ⟨G, hG⟩ := exists_lift R' R (𝟙 N)
  have hL : IsLift (R := R') (R' := R') (0 : N →ₗ[Aᵐᵒᵖ] N)
      fun q => LinearMap.id - (F q).1 ∘ₗ (G q).1 := by
    have h1 := IsLift.id.sub (hF.comp hG)
    rwa [show (𝟙 N : N ⟶ N).1 = LinearMap.id from rfl, LinearMap.id_comp, sub_self] at h1
  have hsub : ∀ {q} (z : BalancedTensorProduct A (R'.term q) H),
      map (F q).1 LinearMap.id (map (G q).1 LinearMap.id z) +
        map (LinearMap.id - (F q).1 ∘ₗ (G q).1) LinearMap.id z = z := fun {q} z => by
    induction z using tmul_induction with
    | zero => simp
    | tmul m x => simp
    | add a b ha hb => simp only [map_add]; rw [add_add_add_comm, ha, hb]
  refine ⟨fun ht z => ?_, fun q hq z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := h.1 ht (map (G 0).1 LinearMap.id z)
    obtain ⟨g, hg⟩ := exists_comp_eq_of_mem_range (LinearMap.id - (F 0).1 ∘ₗ (G 0).1) (R'.d 0).1
      (fun x => (R'.exact_aug _).1 (hL.1 x)) (.inl (R'.projective 0 ht))
    refine ⟨map (F 1).1 LinearMap.id w + map g LinearMap.id z, ?_⟩
    rw [map_add, map_map, show (R'.d 0).1 ∘ₗ (F 1).1 = (F 0).1 ∘ₗ (R.d 0).1 from
      LinearMap.ext (hF.2 0), LinearMap.id_comp, ← map_id_map_id (F 0).1, hw,
      map_id_map_id (R'.d 0).1, show (R'.d 0).1 ∘ₗ g = _ from LinearMap.ext hg]
    exact hsub z
  · have hz' : map (R'.d q).1 (LinearMap.id : H →ₗ[A] H) z = 0 := hz
    obtain ⟨w, hw⟩ := (h.2 q hq (map (G (q + 1)).1 LinearMap.id z)).1
      (hG.map_mem_cycles (q := q + 1) hz)
    obtain ⟨g, hg⟩ := hL.exists_homotopy q (by omega)
    obtain ⟨g', hg'⟩ := exists_comp_eq_of_mem_range
      ((LinearMap.id - (F (q + 1)).1 ∘ₗ (G (q + 1)).1) - g ∘ₗ (R'.d q).1) (R'.d (q + 1)).1
      (fun x => (R'.exact q _).1 (by
        rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hL.2, ← hg, sub_self]))
      (.inl (R'.projective (q + 1) hq))
    refine ⟨map (F (q + 2)).1 LinearMap.id w + map g' LinearMap.id z, ?_⟩
    rw [map_add, map_map, show (R'.d (q + 1)).1 ∘ₗ (F (q + 2)).1 =
      (F (q + 1)).1 ∘ₗ (R.d (q + 1)).1 from LinearMap.ext (hF.2 (q + 1)), LinearMap.id_comp,
      ← map_id_map_id (F (q + 1)).1, hw, map_id_map_id (R'.d (q + 1)).1,
      show (R'.d (q + 1)).1 ∘ₗ g' = _ from LinearMap.ext hg']
    refine (congrArg₂ (· + ·) rfl ?_).trans (hsub z)
    have hsplit : ∀ y : BalancedTensorProduct A (R'.term (q + 1)) H,
        map (LinearMap.id - (F (q + 1)).1 ∘ₗ (G (q + 1)).1 - g ∘ₗ (R'.d q).1) LinearMap.id y +
          map g LinearMap.id (map (R'.d q).1 LinearMap.id y) =
            map (LinearMap.id - (F (q + 1)).1 ∘ₗ (G (q + 1)).1) LinearMap.id y := fun y => by
      induction y using tmul_induction with
      | zero => simp
      | tmul m x => simp
      | add a b ha hb => simp only [map_add]; rw [add_add_add_comm, ha, hb]
    rw [← hsplit z, hz', map_zero, add_zero]
  · rintro ⟨w, rfl⟩
    rw [map_map, show (R'.d q).1 ∘ₗ (R'.d (q + 1)).1 = 0 from LinearMap.ext (R'.d_d q)]
    induction w using tmul_induction with
    | zero => simp
    | tmul m x => simp
    | add a b ha hb => rw [map_add, ha, hb, add_zero]

end RightCutResolution

end FloerLinks.Webster

end
