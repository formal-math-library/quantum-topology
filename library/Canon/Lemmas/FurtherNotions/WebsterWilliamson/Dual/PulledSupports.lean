import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledRestriction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Local
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ZeroSection

/-!
# Restrictions to closed parts and tensor products with linear combinations of maps

An open part of a site gives a quotient of every sheaf, by the sections that vanish off the open
part. These quotients commute with the tensor products with the linear combinations of the maps from
the objects `s Y` to an object.

## Main definitions and results

* `WebsterWilliamson.IsOpenQuotient.pulledRestriction`: the tensor products keep the quotients.
* `WebsterWilliamson.quotientRestrictionIso`: the isomorphism of functors.
-/

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]
  {P : ObjectProperty C}

/-- Tensor products with presheaves whose sections vanish locally off an open part of a site. -/
theorem exists_tensor_map_eq_zero {N : Cᵒᵖ ⥤ ModuleCat.{0} R}
    (h : ∀ (q : C) (b : N.obj (op q)), ∃ T ∈ J q, ∀ ⦃q' : C⦄ (f : q' ⟶ q), T f →
      P q' ∨ N.map f.op b = 0) (A : Cᵒᵖ ⥤ ModuleCat.{0} R) {q : C} (z : (A ⊗ N).obj (op q)) :
    ∃ T ∈ J q, ∀ ⦃q' : C⦄ (f : q' ⟶ q), T f → P q' ∨ (A ⊗ N).map f.op z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨⊤, J.top_mem q, fun _ f _ ↦ .inr (map_zero _)⟩
  | tmul a b =>
    obtain ⟨T, hT, h⟩ := h q b
    exact ⟨T, hT, fun _ f hf ↦ (h f hf).imp_right fun h ↦
      (congrArg (A.map f.op a ⊗ₜ[R] ·) h).trans (tmul_zero _ _)⟩
  | add a b ha hb =>
    obtain ⟨T, hT, h⟩ := ha
    obtain ⟨T', hT', h'⟩ := hb
    exact ⟨T ⊓ T', J.intersection_covering hT hT', fun _ f hf ↦ (h f hf.1).elim .inl fun h₁ ↦
      (h' f hf.2).imp_right fun h₂ ↦ (map_add _ _ _).trans
        ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0))⟩

variable {D : Type 1} [Category.{0} D] [EssentiallySmall.{0} C]
  {hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X} {K M : Sheaf J (ModuleCat.{0} R)} {t : K ⟶ M}

/-- The target of a quotient by the sections that vanish off an open part vanishes on this part. -/
theorem IsOpenQuotient.eq_zero (ht : IsOpenQuotient hP t) {q : C} (hq : P q)
    (x : M.obj.obj (op q)) : x = 0 := by
  have := ht.epi
  have : Presheaf.IsLocallySurjective J t.hom :=
    (Sheaf.isLocallySurjective_iff_epi' _ t).2 inferInstance
  refine section_ext M (Presheaf.imageSieve_mem J t.hom x) fun q' f ⟨y, hy⟩ ↦ ?_
  exact hy.symm.trans ((ht.app_eq_zero (hP f hq) y).trans (map_zero (M.obj.map f.op).hom).symm)

/-- Tensor products with linear combinations of maps keep the quotients by the sections that vanish
off an open part. -/
theorem IsOpenQuotient.pulledRestriction (ht : IsOpenQuotient hP t) (s : C ⥤ D) (X : D) :
    IsOpenQuotient hP (((pulledRestriction J R s).obj X).map t) := by
  have := ht.epi
  let A := s.op ⋙ yoneda.obj X ⋙ ModuleCat.free R
  let G := (WebsterWilliamson.pulledRestriction J R s).obj X
  refine ⟨inferInstance, fun {q} x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · let i := kernel.ι t
    have hN (q : C) (b : (kernel t).obj.obj (op q)) : ∃ T ∈ J q, ∀ ⦃q' : C⦄ (f : q' ⟶ q), T f →
        P q' ∨ (kernel t).obj.map f.op b = 0 := by
      refine ⟨_, (ht.app_eq_zero_iff (i.hom.app (op q) b)).1 (ConcreteCategory.congr_hom
        (congr(($(kernel.condition t)).hom.app (op q))) b), fun q' f hf ↦ hf.imp_right fun hf ↦ ?_⟩
      have : Mono ((sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op q')).map i) := inferInstance
      exact (ModuleCat.mono_iff_injective _).1 this ((ConcreteCategory.congr_hom
        (i.hom.naturality f.op) b).trans (hf.trans (map_zero (i.hom.app (op q')).hom).symm))
    let Γ := sheafToPresheaf J (ModuleCat.{0} R) ⋙ (evaluation _ _).obj (op q)
    have h : ((ShortComplex.mk i t (kernel.condition t)).map (G ⋙ Γ)).Exact :=
      (ShortComplex.exact_kernel t).map_of_mono_of_preservesKernel (G ⋙ Γ) inferInstance
        inferInstance
    obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 h x hx
    let τ := toSheafify J (A ⊗ (kernel t).obj)
    refine J.transitive (Presheaf.imageSieve_mem J τ y) _ fun q' f ⟨z, hz⟩ ↦ ?_
    obtain ⟨T, hT, h⟩ := exists_tensor_map_eq_zero hN A z
    refine J.superset_covering (fun q'' g hg ↦ (h g hg).imp_right fun h ↦ ?_) hT
    have h₁ := ConcreteCategory.congr_hom (τ.naturality g.op) z
    have h₂ := ConcreteCategory.congr_hom ((G.map i).hom.naturality (g ≫ f).op) y
    have h₃ := ConcreteCategory.congr_hom ((G.obj (kernel t)).obj.map_comp f.op g.op) y
    refine h₂.symm.trans ((congrArg ((G.map i).hom.app (op q'')) (h₃.trans
      ((congrArg _ hz.symm).trans (h₁.symm.trans ((congrArg (τ.app (op q'')) h).trans
        (map_zero _)))))).trans (map_zero _))
  · refine section_ext _ hx fun q' f hf ↦ ?_
    have h₁ := ConcreteCategory.congr_hom ((G.map t).hom.naturality f.op) x
    refine hf.elim (fun hf ↦ ?_) fun hf ↦ ?_
    · have h (y : (G.obj M).obj.obj (op q')) : y = 0 :=
        sheafify_eq_zero (P := A ⊗ M.obj) (J.top_mem q') (fun q'' g _ z ↦ by
          have : Subsingleton (M.obj.obj (op q'')) :=
            subsingleton_of_forall_eq 0 (ht.eq_zero (hP g hf))
          exact (TensorProduct.uniqueRight (M := (s.obj q'' ⟶ X) →₀ R)).uniq z) y
      exact (h _).trans (h _).symm
    · exact h₁.symm.trans ((congrArg ((G.map t).hom.app (op q')) hf).trans ((map_zero _).trans
        (map_zero _).symm))

variable {κ : Sheaf J (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R)} {π : 𝟭 _ ⟶ κ}
  (hπ : ∀ K, IsOpenQuotient hP (π.app K)) (s : C ⥤ D)

include hπ in
theorem exists_map_comp_eq (X : D) (K : Sheaf J (ModuleCat.{0} R)) :
    ∃ e : ((pulledRestriction J R s).obj X).obj (κ.obj K) ≅
        κ.obj (((pulledRestriction J R s).obj X).obj K),
      ((pulledRestriction J R s).obj X).map (π.app K) ≫ e.hom = π.app _ :=
  ((hπ K).pulledRestriction s X).exists_iso (hπ _)

/-- Tensor products with linear combinations of maps commute with the quotients by the sections that
vanish off an open part. -/
def quotientRestrictionIso (X : D) :
    κ ⋙ (pulledRestriction J R s).obj X ≅ (pulledRestriction J R s).obj X ⋙ κ :=
  NatIso.ofComponents (fun K ↦ (exists_map_comp_eq hπ s X K).choose) fun {K M} f ↦ by
    have h₁ := (exists_map_comp_eq hπ s X K).choose_spec
    have h₂ := (exists_map_comp_eq hπ s X M).choose_spec
    have := ((hπ K).pulledRestriction s X).epi
    let G := (pulledRestriction J R s).obj X
    have h₃ : G.map (π.app K) ≫ G.map (κ.map f) = G.map f ≫ G.map (π.app M) := by
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (π.naturality f).symm
    refine (cancel_epi (G.map (π.app K))).1 ?_
    refine ((reassoc_of% h₃) _).trans ((congrArg (G.map f ≫ ·) h₂).trans ?_)
    exact (π.naturality (G.map f)).trans ((congrArg (· ≫ κ.map (G.map f)) h₁.symm).trans
      (Category.assoc _ _ _))

theorem map_comp_quotientRestrictionIso (X : D) (K : Sheaf J (ModuleCat.{0} R)) :
    ((pulledRestriction J R s).obj X).map (π.app K) ≫ (quotientRestrictionIso hπ s X).hom.app K =
      π.app (((pulledRestriction J R s).obj X).obj K) :=
  (exists_map_comp_eq hπ s X K).choose_spec

theorem quotientRestrictionIso_naturality {X Y : D} (f : X ⟶ Y) :
    Functor.whiskerLeft κ ((pulledRestriction J R s).map f) ≫ (quotientRestrictionIso hπ s Y).hom =
      (quotientRestrictionIso hπ s X).hom ≫
        Functor.whiskerRight ((pulledRestriction J R s).map f) κ :=
  NatTrans.ext (funext fun K ↦ by
    have := ((hπ K).pulledRestriction s X).epi
    have h₁ := map_comp_quotientRestrictionIso hπ s X K
    have h₂ := map_comp_quotientRestrictionIso hπ s Y K
    let t := (pulledRestriction J R s).map f
    refine (cancel_epi (((pulledRestriction J R s).obj X).map (π.app K))).1 ?_
    refine (t.naturality_assoc (π.app K) _).trans ((congrArg (t.app K ≫ ·) h₂).trans ?_)
    exact (π.naturality (t.app K)).trans ((congrArg (· ≫ κ.map (t.app K)) h₁.symm).trans
      (Category.assoc _ _ _)))

end WebsterWilliamson
