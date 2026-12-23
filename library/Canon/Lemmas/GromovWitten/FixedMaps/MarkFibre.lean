/-
The fibres of the bundle of the tangent lines at a marked point of a fixed stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DefFibre
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# The tangent lines at a marked point of a fixed map

A marked point of a fixed stable map is one of the curve of a vertex, or it is the end of a cover.
In the first case the tangent line of the domain there is that of the curve, and the torus does not
move it.  In the second case it is constant, and the torus acts on it with the weight of the end.

## Main definition

* `GromovWitten.FixedMaps.NaturalRepresentation.tangentLines`: the tangent lines.

## Main result

* `GromovWitten.FixedMaps.hasFibres_markBundle`: they are the fibres of `markBundle`.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Recon (curveDeriv curveDeriv_id)
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The fibres of one curve bundle with a weight. -/
theorem TorusBundle.HasFibres.single {v : Fin a ⊕ Fin b} {ι : Type} [Fintype ι]
    {E : CurveBundle (Γ.genus v) (numPoints Γ m v) fun _ : ι => 1} {u : ℂ}
    {R : NaturalRepresentation Γ m} (ε : ∀ A, R.space A ≃ₗ[ℂ] E.fibre (A.part v))
    (h1 : ∀ A x, ε A (R.action A x) = u • ε A x)
    (h2 : ∀ {A A' : AssembledMap Γ m} (I : A.Iso A') (x : R.space A),
      ε A' (R.map I x) = E.map (I.part v) (I.isNodalIso v) (ε A x))
    (h3 : ∀ {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
      {f : ∀ v k, (A.part v).carrier → ((D k).part v).carrier},
      (∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (f v)) → ∀ x x₀,
        R.TendsTo f x x₀ ↔ E.TendsToVector (f v) (fun k => ε (D k) (x k)) (ε A x₀)) :
    (TorusBundle.single v E u).HasFibres R :=
  ⟨fun A => ε A ≪≫ₗ (LinearEquiv.funUnique Unit ℂ _).symm, fun A x => funext fun _ => h1 A x,
    fun I x => funext fun _ => h2 I x, fun H x x₀ =>
      (h3 H x x₀).trans ⟨fun h _ => h, fun h => h ()⟩⟩

/-- If a marked point lies at a vertex that is a mere point, then one cover ends there. -/
theorem coverEnds_slotVertex_inr {y : Fin (h + n)} {s : Fin e × Bool}
    (hy : IsPoint Γ m (slotVertex Γ m (.inr y)))
    (hs : slotVertex Γ m (.inl s) = slotVertex Γ m (.inr y)) :
    coverEnds Γ m (slotVertex Γ m (.inr y)) = {s} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩,
    fun t ht => by_contra fun hts => ?_⟩
  have h1 := (List.subperm_of_subset (l₁ := [.inr y, .inl s, .inl t]) (by simp [Ne.symm hts])
    (l₂ := slots Γ m (slotVertex Γ m (.inr y))) fun x hx => mem_slots.2 ?_).length_le
  · rw [IsPoint] at hy
    simp only [List.length_cons, List.length_nil] at h1
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [rfl, hs, (Finset.mem_filter.1 ht).2]

variable (Γ m) in
/-- The **tangent lines of the domains at a marked point**.  Tangent vectors converge when they do
so on the curve of a vertex, or on the cover, on which the point lies. -/
def NaturalRepresentation.tangentLines (t : ℂ) (y : Fin (h + n)) : NaturalRepresentation Γ m where
  space A := TangentSpace 𝓘(ℂ) (A.map.curve.mark y)
  addCommGroup _ := inferInstanceAs (AddCommGroup ℂ)
  module _ := inferInstanceAs (Module ℂ ℂ)
  action A := zeroWeight (A.torusField t) (A.map.curve.mark y) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  map {A _} I := (curveDeriv I.domain.toEquiv (A.map.curve.mark y) : ℂ →ₗ[ℂ] ℂ)
  map_action {A A'} I x := by
    refine ((curveDeriv I.domain.toEquiv (A.map.curve.mark y)).map_smul _ x).trans
      (congrArg (· • _) ?_)
    rw [← I.isIso.2.1 y, I.zeroWeight_torusField t (.inr ⟨y, rfl⟩)]
  TendsTo {A D} f x x₀ :=
    (∀ v i (u : ℕ → ℂ) u₀, ¬ IsPoint Γ m v → A.map.curve.mark y = A.curve v ((A.part v).mark i) →
      (∀ k, curveDeriv ((D k).curve v) (((D k).part v).mark i) (u k) = x k) →
        curveDeriv (A.curve v) ((A.part v).mark i) u₀ = x₀ →
          (tangentBundle i).TendsToVector (f v) (fun k => u k) u₀) ∧
    ∀ (s : Fin e × Bool) (u : ℕ → ℂ) u₀, A.map.curve.mark y = A.cover s.1 (endPoint s.2) →
      (∀ k, curveDeriv ((D k).cover s.1) (endPoint s.2) (u k) = x k) →
        curveDeriv (A.cover s.1) (endPoint s.2) u₀ = x₀ → Tendsto u atTop (𝓝 u₀)

/-- The differential of an injective holomorphic map of curves, an isomorphism. -/
def derivEquiv {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {i : X → Y}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hinj : Injective i) (x : X) : ℂ ≃ₗ[ℂ] ℂ :=
  .ofInjectiveEndo (curveDeriv i x : ℂ →ₗ[ℂ] ℂ) <| (injective_iff_map_eq_zero _).2 fun v hv => by
    have h : curveDeriv i x (v • 1) = v • curveDeriv i x 1 := map_smul _ v 1
    rw [smul_eq_mul, mul_one] at h
    exact (mul_eq_zero.1 (h.symm.trans hv)).resolve_right (curveDeriv_ne_zero hi hinj x)

/-- The differentials of the maps of a commutative square. -/
theorem derivEquiv_symm_curveDeriv {X Y X' Y' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X'] [TopologicalSpace Y']
    [ChartedSpace ℂ Y'] [RiemannSurface Y'] {i : X → Y} {i' : X' → Y'} {φ : X → X'} {H : Y → Y'}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hinj : Injective i) (hi' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i')
    (hinj' : Injective i') (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H)
    (h : ∀ x, H (i x) = i' (φ x)) (x : X) (w : ℂ) :
    (derivEquiv hi' hinj' (φ x)).symm (curveDeriv H (i x) w) =
      curveDeriv φ x ((derivEquiv hi hinj x).symm w) := by
  obtain ⟨u, rfl⟩ := (derivEquiv hi hinj x).surjective w
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact ((curveDeriv_comp_at (hH _) (hi _) u).symm.trans (congrArg (curveDeriv · x u)
    (funext h))).trans (curveDeriv_comp_at (hi' _) (hφ _) u)

variable (Γ m) in
/-- **The tangent lines at a marked point** are the fibres of `markBundle`. -/
theorem hasFibres_markBundle (t : ℂ) (y : Fin (h + n)) :
    (markBundle Γ m t y).HasFibres (.tangentLines Γ m t y) := by
  rw [markBundle]
  split_ifs with hy
  · obtain _ | ⟨⟨A⟩⟩ := isEmpty_or_nonempty (AssembledMap Γ m)
    · exact ⟨isEmptyElim, isEmptyElim, fun {A} => isEmptyElim A,
        fun {A} => (IsEmpty.false A).elim⟩
    obtain ⟨s, hs⟩ := A.isAssembly.exists_slotVertex_eq hy
    have hp (A : AssembledMap Γ m) : A.map.curve.mark y = A.cover s.1 (endPoint s.2) :=
      A.isAssembly.mark_cover y s hs.symm (hs ▸ hy)
    have hd (A : AssembledMap Γ m) := (A.isAssembly.cover s.1).1
    have hi (A : AssembledMap Γ m) := (A.isAssembly.cover s.1).2.1.injective
    rw [coverEnds_slotVertex_inr hy hs, Finset.sum_singleton]
    refine .single (fun A => (derivEquiv (hd A) (hi A) (endPoint s.2)).symm ≪≫ₗ
      (LinearEquiv.funUnique Unit ℂ ℂ).symm) (fun A x => funext fun _ => ?_)
      (fun {A A'} I x => funext fun _ => ?_) fun {A D f} H x x₀ => ?_
    · refine ((derivEquiv (hd A) (hi A) _).symm.map_smul _ _).trans (congrArg (· * _) ?_)
      rw [hp, IsAssembly.zeroWeight_cover (A.isRotation t)]
    · refine Eq.trans ?_ ((derivEquiv_symm_curveDeriv (φ := id) (hd A) (hi A) (hd A') (hi A')
        mdifferentiable_id I.domain.mdifferentiable_toFun (I.domain_cover _) (endPoint s.2) x).trans
          ?_)
      · rw [← hp A]
        rfl
      · rw [curveDeriv_id]
        rfl
    · refine Iff.trans ?_
        ((CurveBundle.tendsToVector_trivial_iff (H _)).trans tendsto_pi_nhds).symm
      refine ⟨fun hx _ => hx.2 s _ _ (hp A)
        (fun k => (derivEquiv (hd (D k)) (hi (D k)) _).apply_symm_apply (x k))
        ((derivEquiv (hd A) (hi A) _).apply_symm_apply x₀), fun hx => ⟨fun v i _ _ hv hvi => ?_,
          fun s' u u₀ hs' hu hu₀ => ?_⟩⟩
      · cases A.isAssembly.bijective.injective (a₁ := .inl ⟨⟨v, hv⟩, (A.part v).mark i⟩)
          (a₂ := .inr (s.1, endPoint s.2)) (hvi.symm.trans (hp A))
      · obtain ⟨h2, h3⟩ := Prod.mk.inj (Sum.inr.inj (A.isAssembly.bijective.injective
          (a₁ := .inr (s'.1, endPoint s'.2)) (a₂ := .inr (s.1, endPoint s.2))
          (hs'.symm.trans (hp A))))
        obtain rfl : s' = s := Prod.ext h2 (by
          revert h3
          cases s'.2 <;> cases s.2 <;> simp [endPoint])
        obtain rfl := (derivEquiv (hd A) (hi A) _).symm_apply_eq.2 hu₀.symm
        exact (hx ()).congr fun k =>
          (derivEquiv (hd (D k)) (hi (D k)) _).symm_apply_eq.2 (hu k).symm
  · have hp (A : AssembledMap Γ m) : A.map.curve.mark y =
        A.curve _ ((A.part _).mark ⟨place Γ m (.inr y), place_lt Γ m hy⟩) :=
      A.isAssembly.mark_curve _ _ y hy (exists_getElem?_slots (Γ := Γ) (m := m) _).choose_spec.2
    refine .single (fun A => (derivEquiv (A.isAssembly.curve _ hy).1
      (A.isAssembly.curve _ hy).2.1.injective
      ((A.part _).mark ⟨place Γ m (.inr y), place_lt Γ m hy⟩)).symm) (fun A x => ?_)
      (fun {A A'} I x => ?_) fun {A D f} H x x₀ => ?_
    · refine ((derivEquiv _ _ _).symm.map_smul _ _).trans (congrArg (· • _) ?_)
      rw [hp, A.isAssembly.zeroWeight_curve (A.isRotation t) hy]
    · refine Eq.trans ?_ (derivEquiv_symm_curveDeriv (A.isAssembly.curve _ hy).1
        (A.isAssembly.curve _ hy).2.1.injective (A'.isAssembly.curve _ hy).1
        (A'.isAssembly.curve _ hy).2.1.injective (I.part _).mdifferentiable_toFun
        I.domain.mdifferentiable_toFun (I.domain_curve _ hy) _ x)
      rw [(I.isNodalIso _).2, ← hp A]
      rfl
    · refine ⟨fun hx => hx.1 _ _ _ _ hy (hp A)
        (fun k => (derivEquiv ((D k).isAssembly.curve _ hy).1 _ _).apply_symm_apply (x k))
        ((derivEquiv (A.isAssembly.curve _ hy).1 _ _).apply_symm_apply x₀), fun hx =>
          ⟨fun v i u u₀ hv hvi hu hu₀ => ?_, fun s u u₀ hs => ?_⟩⟩
      · obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj (A.isAssembly.bijective.injective
          (a₁ := .inl ⟨⟨v, hv⟩, (A.part v).mark i⟩) (a₂ := .inl ⟨⟨_, hy⟩, _⟩)
          (hvi.symm.trans (hp A))))
        obtain rfl := congrArg Subtype.val h2
        obtain rfl := (A.part _).injective_mark (eq_of_heq h3)
        obtain rfl := (derivEquiv (A.isAssembly.curve _ hy).1
          (A.isAssembly.curve _ hy).2.1.injective _).symm_apply_eq.2 hu₀.symm
        obtain rfl : (fun k => (derivEquiv ((D k).isAssembly.curve _ hy).1
            ((D k).isAssembly.curve _ hy).2.1.injective _).symm (x k)) = u :=
          funext fun k => (derivEquiv _ _ _).symm_apply_eq.2 (hu k).symm
        exact hx
      · cases A.isAssembly.bijective.injective (a₁ := .inl ⟨⟨_, hy⟩, _⟩)
          (a₂ := .inr (s.1, endPoint s.2)) ((hp A).symm.trans hs)

end GromovWitten.FixedMaps
