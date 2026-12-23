import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Limits.FibreLimitExistence
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.Limits.LimitEdgeTransport
import Canon.Lemmas.InfinityCat.Stable.ConeSquare
import Canon.Lemmas.InfinityCat.StableSections.Values

/-!
# Pullbacks with a zero corner of coCartesian sections

Let `q` be a coCartesian fibration over a quasicategory with stable fibres that have pullbacks,
and with associated functors that keep zero objects and pushouts.  A cospan of coCartesian
sections with zero values at one source has a limit among the coCartesian sections, computed
vertex by vertex: in stable fibres such pullbacks are pushouts, so the transports keep them
(Lurie, *Higher algebra*, Proposition 1.1.4.4).

## Main results

* `InfinityCat.exists_isFinalCone_fullSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {u : K ⟶ S}
  {P : Set (((ihom K).obj X) _⦋0⦌)} {E : Set (K _⦋1⦌)}

open relativeLimitCones

/-- **Pullbacks with a zero corner of coCartesian sections** exist and are computed vertex by
vertex. -/
theorem exists_isFinalCone_fullSections (hq : IsCoCartesianFibration q)
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hlim : ∀ s (d : (Λ[2, 2] : SSet.{u}) ⟶ (fibre q s : SSet.{u})),
      ∃ (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
        (x : (fibre q s : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x)
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧
      ∀ v, IsZeroVertex (fibre q s : SSet.{u}) v → IsZeroVertex (fibre q t : SSet.{u}) (F.app _ v))
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))
    (d : (Λ[2, 2] : SSet.{u}) ⟶ (fullSections q u P : SSet.{u}))
    (h0 : ∀ k, IsZeroVertex (fibre q (u.app _ k) : SSet.{u}) ((fullSectionsValue q u P k).app _
      ((horn₂₂.ι₁₂ ≫ d).app _ (stdSimplex.obj₀Equiv.symm 0)))) :
    ∃ (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u}))
      (x : (fullSections q u P : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧
        IsFinalCone h x ∧
          ∀ k, IsFinalCone (h ≫ fullSectionsValue q u P k)
            ((fullSectionsValue q u P k).app _ x) := by
  have := hq.1
  let L : SSet.{u} := (Λ[2, 2] : SSet.{u})
  let inc : (fullSections q u P : SSet.{u}) ⟶ (sections q u : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  obtain ⟨h, x, hd, hx, hh, hk⟩ := exists_isFinalCone_sections (d ≫ inc)
    (Q := IsLimitInFibre) fun w => by
      obtain ⟨z, hz, hzl⟩ := exists_isLimitInFibre hlim w
      exact ⟨z, hz, isFinalOver_toDiagrams hq z hzl, hzl⟩
  -- the cones as one family over `K`
  let H := MonoidalClosed.uncurry (h ≫ (sections q u).ι)
  have hx' : MonoidalClosed.uncurry (const (X := L) x ≫ (sections q u).ι) =
      fst K L ≫ (homVertexEquiv K X).symm x.1 := by
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, const_comp]
    conv_lhs => rw [show (sections q u).ι.app _ x = x.1 from rfl,
      ← (homVertexEquiv K X).apply_symm_apply x.1]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have hbase : ((homVertexEquiv K X).symm x.1) ≫ q = u := by
    have hxm := (vertex_mem_fibre_iff _ _ _).1 x.2
    exact (homVertexEquiv K S).injective ((congrArg (((ihom K).map q).app _)
      ((homVertexEquiv K X).apply_symm_apply x.1)).trans hxm)
  obtain ⟨c, hcone, hapex⟩ := relativeLimitCones.exists_hom (p := q) (L := L) (T := K)
    (lift (fst _ _ ≫ snd L K) (lift (fst _ _ ≫ fst L K) (snd _ _)) ≫ H)
    ((homVertexEquiv K X).symm x.1) (by
      have e : K ◁ ι₀ ≫ H = fst K L ≫ (homVertexEquiv K X).symm x.1 := by
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hx]
        exact hx'
      ext m ⟨l, k⟩
      exact congrArg (fun φ : K ⊗ L ⟶ X => φ.app m (k, l)) e)
    (by rw [Category.assoc, uncurry_sections_comp, hbase]; rfl)
  -- the values
  have hval : ∀ k, (h ≫ sectionValue q u k) ≫ (fibre q (u.app _ k)).ι = coneAt (c.app _ k) :=
    fun k => by
      rw [coneAt_app, hcone]
      ext m a
      rfl
  have hvalx : ∀ k, ((sectionValue q u k).app _ x).1 = apexAt (c.app _ k) := fun k => by
    refine Eq.trans ?_ (congrArg (fun φ : K ⟶ X => φ.app _ k) hapex).symm
    rw [show x.1 = (sections q u).ι.app _ x from rfl, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact congrArg ((MonoidalClosed.uncurry (sections q u).ι).app (op ⦋0⦌))
      (Prod.ext (const_app_vertex k x) (const_app_vertex x k).symm)
  have hcv : ∀ k, IsLimitInFibre (c.app _ k) := fun k => by
    obtain ⟨z, hz, hza, -, hzl⟩ := hk k
    rwa [show c.app _ k = z from relativeLimitCones.vertex_ext
      (by
        rw [hz, coneAt_app, hcone]
        ext m a
        rfl)
      ((congrArg (fun φ : K ⟶ X => φ.app _ k) hapex).trans hza.symm)]
  have hxP : x.1 ∈ P := by
    refine (hP x.1 x.2).2 fun e he => ?_
    let c' : Δ[1] ⟶ relativeLimitCones q L := SSet.yonedaEquiv.symm e ≫ c
    let k₀ : K _⦋0⦌ := K.δ 1 e
    have hk₀ : c'.app _ (stdSimplex.obj₀Equiv.symm 0) = c.app _ k₀ :=
      congrArg (c.app _) (yonedaEquiv_symm_app_zero e)
    have hk₁ : c'.app _ (stdSimplex.obj₀Equiv.symm 1) = c.app _ (K.δ 0 e) :=
      congrArg (c.app _) (yonedaEquiv_symm_app_one e)
    let f : Edge (u.app _ k₀) (u.app _ (K.δ 0 e)) :=
      Edge.mk (u.app _ e) (δ_naturality_apply u 1 e).symm (δ_naturality_apply u 0 e).symm
    obtain ⟨F, hFa, hFc, hF0⟩ := hF f
    have hfin : IsFinalCone (h ≫ sectionValue q u k₀) ((sectionValue q u k₀).app _ x) :=
      hcv k₀ _ _ _ (hval k₀) (hvalx k₀)
    have hedge := isCoCartesianEdge_apex_of_associatedFunctor hq f hFa c'
      (by
        rw [apex, Category.assoc, Category.assoc, show c ≫ pullback.snd _ _ ≫ q = u from
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hapex).trans hbase),
          yonedaEquiv_symm_comp]
        rfl)
      (hk₁ ▸ hcv _)
      (fun l => by
        have hdl : (d.app _ l).1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
        have hl := (hP _ (d.app _ l).2.1).1 hdl e he
        rw [show (d.app _ l).1 = (d ≫ inc ≫ (sections q u).ι).app _ l from rfl,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← SSet.yonedaEquiv.apply_symm_apply e,
          ← SSet.yonedaEquiv_comp] at hl
        convert hl using 2
        rw [diagram_comp_toDiagrams]
        have e₀ : MonoidalClosed.uncurry (d ≫ inc ≫ (sections q u).ι) = K ◁ ι₁ ≫ H := by
          rw [← Category.assoc, ← hd, Category.assoc, MonoidalClosed.uncurry_natural_left]
        rw [e₀, cone_natural, hcone]
        ext m t
        rfl)
      (h ≫ sectionValue q u k₀) ((sectionValue q u k₀).app _ x)
      ((hval k₀).trans (congrArg coneAt hk₀).symm)
      ((hvalx k₀).trans (congrArg apexAt hk₀).symm)
      (hfin.comp_of_isStableCategory (hst _) (hst _) hFc hF0
        (by rw [← Category.assoc, hx, const_comp])
        (by
          convert h0 k₀ using 1
          rw [← Category.assoc ι₁, hd]
          rfl))
    rw [apex, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hedge
    rwa [← hapex]
  have hhP : ∀ b, (h ≫ (sections q u).ι).app _ b ∈ P := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine (congrArg (fun φ : L ⟶ (sections q u : SSet.{u}) => (φ.app _ l).1 ∈ P) hx).mpr ?_
      rw [const_app_vertex]
      exact hxP
    · exact (congrArg (fun φ : L ⟶ (sections q u : SSet.{u}) => (φ.app _ l).1 ∈ P) hd).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2)
  let h' : L ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u}) :=
    Subcomplex.lift (h ≫ (sections q u).ι) (le_inf (by
      rintro m _ ⟨y, rfl⟩
      exact (h.app m y).2) (range_le_fullSubcomplex _ hhP))
  let x' : (fullSections q u P : SSet.{u}) _⦋0⦌ :=
    ⟨x.1, x.2, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩
  have hinc : h' ≫ inc = h := by
    ext m y
    rfl
  refine ⟨h', x', ?_, ?_, IsFinalCone.of_isFullInclusion (isFullInclusion_fullSections q u P)
    (show IsFinalCone (h' ≫ inc) (inc.app _ x') by rw [hinc]; exact hh), fun k => ?_⟩
  · ext m l
    exact Subtype.ext (congrArg (fun φ : L ⟶ (sections q u : SSet.{u}) => (φ.app m l).1) hd)
  · rw [← cancel_mono inc, Category.assoc, hinc, hx, const_comp]
    rfl
  · change IsFinalCone (h' ≫ inc ≫ sectionValue q u k) _
    rw [← Category.assoc, hinc]
    exact hcv k _ _ _ (hval k) (hvalx k)

end InfinityCat
