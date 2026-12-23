import Canon.Lemmas.Grothendieck.EquivOfStructureConstants
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.Grothendieck.VecGGroupRing

/-!
# Based isomorphisms of Grothendieck rings

Two facts on ring isomorphisms of Grothendieck rings that carry the classes of the simple
objects onto the classes of the simple objects.

* `TensorCat.GrothendieckRing.exists_ringEquiv_of_fusionCoeff_eq`: for fusion categories over
  an algebraically closed field, a bijection between the isomorphism classes of simple objects
  that preserves the fusion multiplicities extends to such an isomorphism.
* `TensorCat.VecG.exists_ringEquiv_bijOn_simpleClasses_iff`: for the categories `Vec_G^ω` and
  `Vec_H^ω'` of graded vector spaces, over any fields and with any cocycles, such an
  isomorphism exists exactly when the groups `G` and `H` are isomorphic.
* `TensorCat.GrothendieckRing.exists_addEquiv_bijOn_simpleClasses` and
  `TensorCat.VecG.exists_addEquiv_bijOn_simpleClasses`: an isomorphism of the additive groups
  alone, with the same property, exists as soon as the simple classes, or the groups, are in
  bijection.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v v' u u'

namespace GrothendieckRing

/-- The sum of a finitely supported integral function given by its values on a finite type, against
a family of elements of an abelian group, is the sum of the multiples. -/
theorem finsupp_sum_zsmul_eq {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M] (n : ι → ℤ)
    (g : ι → M) :
    (Finsupp.equivFunOnFinite.symm n).sum (fun c m => m • g c) = ∑ c, n c • g c := by
  rw [Finsupp.sum_fintype _ (fun c m => m • g c) fun c => zero_smul ℤ (g c)]
  rfl

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [Fintype (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D] [Fintype (SimpleClass D)]

/-- **Equal fusion rules give a based isomorphism.** For fusion categories `C` and `D` over an
algebraically closed field, a bijection `σ` between the isomorphism classes of simple objects
that preserves the fusion multiplicities extends to a ring isomorphism of the Grothendieck
rings, which maps the class of the representative of `a` to the class of the representative of
`σ a` and the set of classes of simple objects of `C` onto that of `D`. -/
theorem exists_ringEquiv_of_fusionCoeff_eq (σ : SimpleClass C ≃ SimpleClass D)
    (hσ : ∀ a b c : SimpleClass C,
      fusionCoeff k (σ a).out (σ b).out (σ c).out = fusionCoeff k a.out b.out c.out) :
    ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
      (∀ a : SimpleClass C, e (mk a.out) = mk (σ a).out) ∧
        e '' simpleClasses C = simpleClasses D := by
  classical
  refine exists_ringEquiv_of_forall_exists_finsupp k (fun a : SimpleClass C => a.out)
    (fun a : SimpleClass C => (σ a).out) (fun a => inferInstance) (fun a => inferInstance)
    (fun a b h => SimpleClass.eq_of_nonempty_out_iso h)
    (fun a b h => σ.injective (SimpleClass.eq_of_nonempty_out_iso h))
    (fun Z hZ => SimpleClass.exists_nonempty_iso_out Z hZ)
    (fun Z hZ => by
      obtain ⟨d, hd⟩ := SimpleClass.exists_nonempty_iso_out Z hZ
      exact ⟨σ.symm d, by rwa [σ.apply_symm_apply]⟩)
    (fun a b => ?_)
  refine ⟨Finsupp.equivFunOnFinite.symm fun c => (fusionCoeff k a.out b.out c.out : ℤ), ?_, ?_⟩
  · rw [mk_tensor, mk_out_mul_mk_out k a b]
    exact (finsupp_sum_zsmul_eq _ fun c : SimpleClass C => (mk c.out : GrothendieckRing C)).symm
  · rw [mk_tensor, mk_out_mul_mk_out k (σ a) (σ b), ← σ.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
      (finsupp_sum_zsmul_eq _ fun c : SimpleClass C => (mk (σ c).out : GrothendieckRing D)).symm
    rw [hσ]

end GrothendieckRing

namespace GrothendieckRing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]
  (k' : Type w') [Field k'] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k' D]
  [MonoidalCategory D] [IsMultitensor k' D] [IsSemisimple D]

include k k' in
/-- For semisimple multitensor categories, a bijection between the isomorphism classes of
simple objects extends to an isomorphism of the additive groups of the Grothendieck rings that
maps the set of classes of simple objects bijectively onto the set of classes of simple
objects. -/
theorem exists_addEquiv_bijOn_simpleClasses (σ : SimpleClass C ≃ SimpleClass D) :
    ∃ e : GrothendieckRing C ≃+ GrothendieckRing D,
      Set.BijOn e (simpleClasses C) (simpleClasses D) := by
  obtain ⟨b, hb⟩ := exists_basis_range_eq_simpleClasses k (C := C)
  obtain ⟨b', hb'⟩ := exists_basis_range_eq_simpleClasses k' (C := D)
  refine ⟨(b.equiv b' σ).toAddEquiv, ?_⟩
  have h1 : ((b.equiv b' σ).toAddEquiv : GrothendieckRing C → GrothendieckRing D) ∘ b =
      b' ∘ σ := funext fun a => b.equiv_apply a b' σ
  have h2 : ((b.equiv b' σ).toAddEquiv : GrothendieckRing C → GrothendieckRing D) ''
      simpleClasses C = simpleClasses D := by
    rw [← hb, ← hb', ← Set.range_comp, h1, Set.range_comp, σ.range_eq_univ, Set.image_univ]
  rw [← h2]
  exact (b.equiv b' σ).toAddEquiv.injective.injOn.bijOn_image

end GrothendieckRing

namespace VecG

variable (k : Type w) [Field k] {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  (k' : Type w') [Field k'] {H : Type v'} [Group H] (ω' : groupCohomology.mulCocycles₃ H k'ˣ)

/-- **Pointed categories have isomorphic based Grothendieck rings exactly when their groups
are isomorphic.** For groups `G` and `H`, fields `k` and `k'` and 3-cocycles `ω` and `ω'`,
there is a ring isomorphism between the Grothendieck rings of `Vec_G^ω` over `k` and of
`Vec_H^ω'` over `k'` that maps the set of classes of simple objects bijectively onto the set of
classes of simple objects if and only if `G` and `H` are isomorphic groups. -/
theorem exists_ringEquiv_bijOn_simpleClasses_iff :
    (∃ e : GrothendieckRing (VecG k ω) ≃+* GrothendieckRing (VecG k' ω'),
      Set.BijOn e (GrothendieckRing.simpleClasses (VecG k ω))
        (GrothendieckRing.simpleClasses (VecG k' ω'))) ↔ Nonempty (G ≃* H) := by
  obtain ⟨φ, -, hφ⟩ := exists_ringEquiv_grothendieckRing k ω
  obtain ⟨ψ, -, hψ⟩ := exists_ringEquiv_grothendieckRing k' ω'
  constructor
  · rintro ⟨e, he⟩
    let θ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ H := (φ.trans e).trans ψ.symm
    have hinjG : Function.Injective (MonoidAlgebra.of ℤ G) := MonoidAlgebra.of_injective
    have hinjH : Function.Injective (MonoidAlgebra.of ℤ H) := MonoidAlgebra.of_injective
    have hmem : ∀ g : G, ∃ h : H, MonoidAlgebra.of ℤ H h = θ (MonoidAlgebra.of ℤ G g) := by
      intro g
      have h1 : φ (MonoidAlgebra.of ℤ G g) ∈ GrothendieckRing.simpleClasses (VecG k ω) := by
        rw [← hφ]
        exact Set.mem_image_of_mem _ (Set.mem_range_self g)
      have h2 := he.mapsTo h1
      rw [← hψ] at h2
      obtain ⟨_, ⟨h, rfl⟩, hh⟩ := h2
      refine ⟨h, ?_⟩
      change _ = ψ.symm (e (φ _))
      rw [← hh, RingEquiv.symm_apply_apply]
    choose f hf using hmem
    have hfmul : ∀ g₁ g₂ : G, f (g₁ * g₂) = f g₁ * f g₂ := by
      intro g₁ g₂
      apply hinjH
      rw [hf, map_mul, map_mul, map_mul, hf, hf]
    have hfinj : Function.Injective f := by
      intro g₁ g₂ h
      apply hinjG
      apply θ.injective
      rw [← hf, ← hf, h]
    have hfsurj : Function.Surjective f := by
      intro h
      have h1 : ψ (MonoidAlgebra.of ℤ H h) ∈ GrothendieckRing.simpleClasses (VecG k' ω') := by
        rw [← hψ]
        exact Set.mem_image_of_mem _ (Set.mem_range_self h)
      obtain ⟨x, hx, hxh⟩ := he.surjOn h1
      rw [← hφ] at hx
      obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hx
      refine ⟨g, ?_⟩
      apply hinjH
      rw [hf]
      change ψ.symm (e (φ _)) = _
      rw [hxh, RingEquiv.symm_apply_apply]
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hfmul) ⟨hfinj, hfsurj⟩⟩
  · rintro ⟨t⟩
    let θ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ H := MonoidAlgebra.mapDomainRingEquiv ℤ t
    have hθ : ∀ g : G, θ (MonoidAlgebra.of ℤ G g) = MonoidAlgebra.of ℤ H (t g) := by
      intro g
      simp [θ, MonoidAlgebra.of_apply]
    refine ⟨(φ.symm.trans θ).trans ψ, ?_⟩
    have himg : ((φ.symm.trans θ).trans ψ) '' GrothendieckRing.simpleClasses (VecG k ω) =
        GrothendieckRing.simpleClasses (VecG k' ω') := by
      rw [← hφ, ← hψ]
      ext y
      constructor
      · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩
        refine ⟨_, Set.mem_range_self (t g), ?_⟩
        change _ = ψ (θ (φ.symm (φ _)))
        rw [RingEquiv.symm_apply_apply, hθ]
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        refine ⟨_, Set.mem_image_of_mem _ (Set.mem_range_self (t.symm h)), ?_⟩
        change ψ (θ (φ.symm (φ _))) = _
        rw [RingEquiv.symm_apply_apply, hθ, MulEquiv.apply_symm_apply]
    rw [← himg]
    exact (RingEquiv.injective _).injOn.bijOn_image

/-- For groups `G` and `H` in bijection, there is an isomorphism between the additive groups of
the Grothendieck rings of `Vec_G^ω` and of `Vec_H^ω'` that maps the set of classes of simple
objects bijectively onto the set of classes of simple objects. -/
theorem exists_addEquiv_bijOn_simpleClasses (t : G ≃ H) :
    ∃ e : GrothendieckRing (VecG k ω) ≃+ GrothendieckRing (VecG k' ω'),
      Set.BijOn e (GrothendieckRing.simpleClasses (VecG k ω))
        (GrothendieckRing.simpleClasses (VecG k' ω')) := by
  have : IsMultitensor k (VecG k ω) := (isTensor (k := k) (ω := ω)).toIsMultitensor
  have : IsSemisimple (VecG k ω) := isSemisimple k ω
  have : IsMultitensor k' (VecG k' ω') := (isTensor (k := k') (ω := ω')).toIsMultitensor
  have : IsSemisimple (VecG k' ω') := isSemisimple k' ω'
  exact GrothendieckRing.exists_addEquiv_bijOn_simpleClasses k k'
    (((simpleClassEquiv k ω).symm.trans t).trans (simpleClassEquiv k' ω'))

end VecG

end TensorCat
