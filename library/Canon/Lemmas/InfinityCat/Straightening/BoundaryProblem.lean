import Canon.Lemmas.InfinityCat.LeftStraighten.SystemBoundary
import Canon.Lemmas.InfinityCat.Straightening.BoundarySystem
import Canon.Lemmas.InfinityCat.Straightening.SystemVertex

/-!
# Boundary problems for coCartesian systems over the coherent nerve

A map from `∂Δ[n + 1]` to coCartesian systems over `S` that lifts the boundary of a simplex `z` of
the nerve of coCartesian fibrations amounts to a coCartesian family over `S ⊗ ∂Δ[n + 1]` with
transports along the proper chains that follow `z` and preserve coCartesian edges.  So coCartesian
systems are a trivial fibration over the nerve once such data extend to coCartesian systems with
the simplex `z`.

## Main results

* `InfinityCat.Straightening.exists_system_of_toNerve_eq`.
* `InfinityCat.Straightening.exists_boundaryData`.
* `InfinityCat.Straightening.trivialFibrations_coCartesianSystemsToNerve_of`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityFoundations
open CoherentNerve (Chains chainValue)

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}} {n : ℕ}

/-- A coCartesian system over a restriction of a simplex of the nerve has the objects of the
simplex and its functions along paths as transports. -/
theorem exists_system_of_toNerve_eq {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (z : (coCartesianFibrationCategory S).obj (op ⦋n⦌))
    (q : (coCartesianSystems S).obj (op ⦋m⦌))
    (h : (coCartesianSystemsToNerve S).app (op ⦋m⦌) q =
      (coCartesianFibrationCategory S).map θ.op z) :
    ∃ σ : System q.1.family (fun a => (overDiagram z).obj ⟨⟨θ.toOrderHom a⟩⟩),
      q.1 = ⟨_, _, σ⟩ ∧
      ∀ (a b : ULift.{u} (Fin (m + 1))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
        (x : ((overDiagram z).obj ⟨θ.toOrderHom.uliftMap a⟩).left.obj d),
        σ.along s x = pathValue (overDiagram z) (Chains.push θ.toOrderHom.uliftMap s) x := by
  obtain ⟨⟨e, X, σ⟩, hq⟩ := q
  obtain rfl : X = fun a => (overDiagram z).obj ⟨⟨θ.toOrderHom a⟩⟩ :=
    funext fun a => congrArg (fun F : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (m + 1)))) (coCartesianSubcategory S).Obj =>
        (coCartesianSubcategory S).inclusion.obj (F.obj ⟨⟨a⟩⟩)) h
  refine ⟨σ, rfl, fun a b d s x => ?_⟩
  have hs : (⟨vertexObj hq a.down, vertexObj hq b.down,
      ⟨σ.value a b d s, value_mem_coCartesianMappingSpace hq s⟩⟩ :
        Σ A B : (coCartesianSubcategory S).Obj,
          (coCartesianMappingSpace A.1 B.1 : SSet.{u}).obj d) = _ :=
    (congrArg (fun F => chainValue F d ⟨a, b, s⟩) h).trans
      (CoherentNerve.chainValue_map (C := (coCartesianSubcategory S).Obj) z θ d (i := a) (j := b) s)
  have hv := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hs).2)).2
  refine Eq.trans ?_ (congrArg (fun v : (coCartesianMappingSpace
    ((overDiagram z).obj ⟨θ.toOrderHom.uliftMap a⟩)
    ((overDiagram z).obj ⟨θ.toOrderHom.uliftMap b⟩) : SSet.{u}).obj d =>
      v.1.1.app d (𝟙 d) x) hv)
  refine (congrArg (σ.along · x) ?_).trans (System.value_app σ s d (𝟙 d) x).symm
  exact (Functor.map_id_apply (Chains a b) d s).symm

/-- A chain of paths that avoids a vertex comes from the opposite face. -/
theorem exists_push_eq {v : Fin (n + 2)} {a' b' : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (ULift.up.{u} ((SimplexCategory.δ v).toOrderHom a'))
      (ULift.up ((SimplexCategory.δ v).toOrderHom b'))).obj d)
    (hv : v ∉ out.mem ((out.ofPath _ _).app d s) (Fin.last _)) :
    ∃ s' : (Chains (ULift.up.{u} a') (ULift.up b')).obj d,
      Chains.push (SimplexCategory.δ v).toOrderHom.uliftMap s' = s := by
  obtain ⟨J, hJ⟩ := out.exists_face_eq ((out.ofPath _ _).app d s) hv
  have hab : a' ≤ b' := (Fin.strictMono_succAbove v).le_iff_le.1
    ((s.obj 0).left_le (ULift.up _) (s.obj 0).right)
  refine ⟨(out.toPath a' b' hab).app d J, out.ofPath_injective ?_⟩
  refine (out.ofPath_push (SimplexCategory.δ v).toOrderHom _).trans ?_
  rw [out.ofPath_toPath, ← out.below_image]
  exact (congrArg ((out.below _ _ _).app d) hJ).trans
    (out.below_of_forall_eq _ _ (out.maxHom_ofPath s))

section Faces

variable {B : SSet.{u}} {j : B ⟶ S ⊗ Δ[n + 1]} [Mono j] {g : Fin (n + 2) → (S ⊗ Δ[n] ⟶ B)}
  {e : Family B} {X : Fin (n + 2) → Over S}

/-- Along a chain from a face the transports on proper chains are those of the system on it. -/
theorem app_toPartialSystem (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v))
    (σ : ∀ v : Fin (n + 2), System (e.pull (g v))
      fun a => X ((SimplexCategory.δ v).toOrderHom a))
    (hσ : FaceSystems.Agree σ) (v : Fin (n + 2)) (a : Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (X ((SimplexCategory.δ v).toOrderHom a)).left.obj d) (J : (out.{u} a).obj d)
    {I : (out.{u} ((SimplexCategory.δ v).toOrderHom a)).obj d}
    (hJ : (out.image (SimplexCategory.δ v).toOrderHom a).app d J = I)
    (hI : I ∈ (out.proper _).obj d) :
    (FaceSystems.toPartialSystem σ hg hσ).app _ x I hI = FaceSystems.faceApp σ v a x J := by
  subst hJ
  exact FaceSystems.faceMap_image σ hg hσ v a x J hI

end Faces

/-- Transports on proper chains that come from systems on the faces follow `z` along paths if
those systems do. -/
theorem agreesAlong_toPartialSystem {z : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (n + 2)))) (Over S)} {B : SSet.{u}}
    {j : B ⟶ S ⊗ Δ[n + 1]} [Mono j] {g : Fin (n + 2) → (S ⊗ Δ[n] ⟶ B)}
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) {e : Family B}
    (σ : ∀ v : Fin (n + 2), System (e.pull (g v))
      fun a => z.obj ⟨⟨(SimplexCategory.δ v).toOrderHom a⟩⟩)
    (hσ : FaceSystems.Agree (X := fun i => z.obj ⟨⟨i⟩⟩) σ)
    (halong : ∀ v (a b : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
      (x : (z.obj ⟨(SimplexCategory.δ v).toOrderHom.uliftMap a⟩).left.obj d),
      (σ v).along s x =
        pathValue z (Chains.push (SimplexCategory.δ v).toOrderHom.uliftMap s) x) :
    (FaceSystems.toPartialSystem σ hg hσ).AgreesAlong := by
  rintro ⟨a⟩ ⟨b⟩ d s x hs
  obtain ⟨v, hv⟩ : ∃ v, v ∉ out.mem ((out.ofPath _ _).app d s) (Fin.last d.unop.len) := by
    by_contra h
    push Not at h
    exact hs (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨a', rfl⟩ : ∃ a', (SimplexCategory.δ v).toOrderHom a' = a :=
    Fin.exists_succAbove_eq fun h => hv (h ▸ out.self_mem _ _)
  obtain ⟨b', rfl⟩ : ∃ b', (SimplexCategory.δ v).toOrderHom b' = b :=
    Fin.exists_succAbove_eq fun h =>
      hv (h ▸ (out.mem_ofPath s _).2 (s.obj (Fin.last _)).right)
  obtain ⟨s', rfl⟩ := exists_push_eq s hv
  have hI := out.ofPath_push (SimplexCategory.δ v).toOrderHom s'
  -- along the face `v` both sides are transports of the system on it
  have hpoint : FaceSystems.faceApp (X := fun i => z.obj ⟨⟨i⟩⟩) σ v b' ((σ v).along s' x)
        (out.single b' d) =
      FaceSystems.faceApp (X := fun i => z.obj ⟨⟨i⟩⟩) σ v a' x
        ((out.ofPath ⟨a'⟩ ⟨b'⟩).app d s') :=
    congrArg ((e.pullMap (g v)).app d) ((σ v).map_point b' _ _)
  rw [halong v ⟨a'⟩ ⟨b'⟩ d s' x] at hpoint
  exact (app_toPartialSystem (X := fun i => z.obj ⟨⟨i⟩⟩) hg σ hσ v b' _ _
      (out.image_single _ _) _).trans
    (hpoint.trans
      (app_toPartialSystem (X := fun i => z.obj ⟨⟨i⟩⟩) hg σ hσ v a' x _ hI.symm hs).symm)

/-- Transports on proper chains from the faces of a coCartesian family preserve coCartesian edges
if those of the faces do. -/
theorem isCoCartesianEdge_toPartialSystem {X : Fin (n + 2) → Over S} {B : SSet.{u}}
    {j : B ⟶ S ⊗ Δ[n + 1]} [Mono j] {g : Fin (n + 2) → (S ⊗ Δ[n] ⟶ B)}
    (hg : ∀ v, g v ≫ j = S ◁ SSet.stdSimplex.map (SimplexCategory.δ v)) {e : Family B}
    (he : IsCoCartesianFamily e)
    (σ : ∀ v : Fin (n + 2), System (e.pull (g v))
      fun a => X ((SimplexCategory.δ v).toOrderHom a))
    (hσ : FaceSystems.Agree σ) (hpres : ∀ v, SystemPreserves (σ v))
    (i : Fin (n + 2)) (x : (X i).left _⦋1⦌) (I : (out.{u} i).obj (op ⦋1⦌))
    (hI : I ∈ (out.proper i).obj (op ⦋1⦌)) (hx : IsCoCartesianEdge (X i).hom x) :
    IsCoCartesianEdge e.proj ((FaceSystems.toPartialSystem σ hg hσ).app i x I hI) := by
  obtain ⟨v, a, ha, x', J, hx', -, hz⟩ := FaceSystems.isFaceValue_faceMap σ hg hσ x hI
  refine Eq.mpr (congrArg (IsCoCartesianEdge e.proj) hz) ?_
  refine (isCoCartesianEdge_app_iff_of_isPullback he (isPullback_pullMap e _) _).2
    (hpres v a (x', J) ?_)
  subst ha
  rwa [eq_of_heq hx']

/-- Compatible coCartesian systems on the faces of a family over `S ⊗ ∂Δ[n + 1]`, over the faces
of a simplex `z` of the nerve, give transports on the proper chains that follow `z` and preserve
coCartesian edges, and a system extending these restricts to them. -/
theorem exists_boundaryData {e : Family (S ⊗ (∂Δ[n + 1] : SSet.{u}))}
    (he : IsCoCartesianFamily e) (q : Fin (n + 2) → (coCartesianSystems S).obj (op ⦋n⦌))
    (hfam : ∀ v, (q v).1.family = e.pull (S ◁ boundary.ι v))
    (hcompat : ∀ (m : SimplexCategory) (v w : Fin (n + 2)) (θ θ' : m ⟶ ⦋n⦌),
      θ ≫ SimplexCategory.δ v = θ' ≫ SimplexCategory.δ w →
        (q v).1.restrict θ = (q w).1.restrict θ')
    (z : (coCartesianFibrationCategory S).obj (op ⦋n + 1⦌))
    (hz : ∀ v, (coCartesianSystemsToNerve S).app (op ⦋n⦌) (q v) =
      (coCartesianFibrationCategory S).map (SimplexCategory.δ v).op z) :
    ∃ p : PartialSystem (boundaryIncl S n) e
        fun i => (overDiagram z).obj ⟨⟨i⟩⟩,
      p.AgreesAlong ∧
      (∀ i x I hI, IsCoCartesianEdge ((overDiagram z).obj ⟨⟨i⟩⟩).hom x →
        IsCoCartesianEdge e.proj (p.app (d := op ⦋1⦌) i x I hI)) ∧
      ∀ (E : Family (S ⊗ Δ[n + 1]))
        (h : E.pull (boundaryIncl S n) = e)
        (τ : System E fun i => (overDiagram z).obj ⟨⟨i⟩⟩),
        (∀ i d x I hI, (τ.map i).app d (x, I) =
          (eqToHom (congrArg Family.total h.symm) ≫
            E.pullMap (boundaryIncl S n)).app d
              (p.app i x I hI)) →
        ∀ v, (⟨E, _, τ⟩ : SystemSimplex S ⦋n + 1⦌).restrict (SimplexCategory.δ v) = (q v).1 := by
  have hsys : ∀ v, ∃ σ : System (e.pull (S ◁ boundary.ι v))
      (fun a => (overDiagram z).obj ⟨⟨(SimplexCategory.δ v).toOrderHom a⟩⟩),
      (q v).1 = ⟨_, _, σ⟩ ∧ ∀ (a b : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ)
        (s : (Chains a b).obj d)
        (x : ((overDiagram z).obj ⟨(SimplexCategory.δ v).toOrderHom.uliftMap a⟩).left.obj d),
        σ.along s x =
          pathValue (overDiagram z) (Chains.push (SimplexCategory.δ v).toOrderHom.uliftMap s) x :=
    fun v => hfam v ▸ exists_system_of_toNerve_eq _ z (q v) (hz v)
  choose σ hσ halong using hsys
  have hg : ∀ v, S ◁ boundary.ι.{u} v ≫ boundaryIncl S n =
      S ◁ SSet.stdSimplex.map (SimplexCategory.δ v) := fun v => by
    rw [← MonoidalCategory.whiskerLeft_comp, boundary.ι_ι]
    rfl
  have := mono_boundaryIncl S n
  have hagree : FaceSystems.Agree (X := fun i => (overDiagram z).obj ⟨⟨i⟩⟩) σ :=
    fun m v w θ θ' h => by
      rw [← hσ v, ← hσ w]
      exact hcompat m v w θ θ' h
  have hpres : ∀ v, SystemPreserves (σ v) := fun v => by
    have h : IsCoCartesianSimplex ⦋n⦌ (q v).1 := (q v).2
    rw [hσ v] at h
    exact h.preserves
  refine ⟨FaceSystems.toPartialSystem (X := fun i => (overDiagram z).obj ⟨⟨i⟩⟩) σ hg hagree,
    agreesAlong_toPartialSystem (z := overDiagram z) hg σ hagree halong, ?_, fun E h τ hτ v => ?_⟩
  · exact fun i x I hI =>
      isCoCartesianEdge_toPartialSystem (X := fun i => (overDiagram z).obj ⟨⟨i⟩⟩) hg he σ hagree
        hpres i x I hI
  · subst h
    rw [hσ v]
    exact FaceSystems.restrict_eq (X := fun i => (overDiagram z).obj ⟨⟨i⟩⟩) σ hg hagree τ hτ v

/-- **The criterion for the second trivial fibration.** CoCartesian systems form a trivial
fibration over the nerve of coCartesian fibrations if transports on the proper chains over the
boundary that follow a simplex `z` of the nerve and preserve coCartesian edges extend to a
coCartesian system with the simplex `z`. -/
theorem trivialFibrations_coCartesianSystemsToNerve_of
    (hfill : ∀ (n : ℕ) (z : (coCartesianFibrationCategory S).obj (op ⦋n + 1⦌))
      (e : Family (S ⊗ (∂Δ[n + 1] : SSet.{u}))), IsCoCartesianFamily e →
      ∀ p : PartialSystem (boundaryIncl S n) e
          fun i => (overDiagram z).obj ⟨⟨i⟩⟩,
        p.AgreesAlong →
        (∀ i x I hI, IsCoCartesianEdge ((overDiagram z).obj ⟨⟨i⟩⟩).hom x →
          IsCoCartesianEdge e.proj (p.app (d := op ⦋1⦌) i x I hI)) →
        ∃ (E : Family (S ⊗ Δ[n + 1]))
          (h : E.pull (boundaryIncl S n) = e)
          (τ : System E fun i => (overDiagram z).obj ⟨⟨i⟩⟩)
          (hτ : IsCoCartesianSimplex ⦋n + 1⦌ ⟨E, _, τ⟩),
          (∀ i d x I hI, (τ.map i).app d (x, I) =
            (eqToHom (congrArg Family.total h.symm) ≫
              E.pullMap (boundaryIncl S n)).app d
                (p.app i x I hI)) ∧
          toNerve hτ = z) :
    SSet.trivialFibrations (coCartesianSystemsToNerve S) := by
  rw [SSet.trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  cases n with
  | zero =>
    obtain ⟨r, hr⟩ := exists_coCartesianSystems_vertex (SSet.yonedaEquiv g)
    refine ⟨⟨⟨SSet.yonedaEquiv.symm r, boundary.hom_ext₀, ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact (Equiv.symm_apply_eq _).2 hr
  | succ n =>
    obtain ⟨e, he, hfam⟩ := exists_boundaryFamily IsCoCartesianFamily.property
      (fun _ q hq => (onSimplices_isCoCartesianFamily_iff q.family).2
        (IsCoCartesianSimplex.family hq)) f
    have hz : ∀ v, (coCartesianSystemsToNerve S).app (op ⦋n⦌)
          (SSet.yonedaEquiv (boundary.ι v ≫ f)) =
        (coCartesianFibrationCategory S).map (SimplexCategory.δ v).op (SSet.yonedaEquiv g) :=
      fun v => by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, boundary.ι_ι_assoc]
        exact (SSet.yonedaEquiv_naturality _ _).symm
    have he' := (onSimplices_isCoCartesianFamily_iff e).1 he
    obtain ⟨p, hpa, hpp, hp⟩ := exists_boundaryData he' _ hfam (fun _ => faces_restrict_eq f) _ hz
    obtain ⟨E, h, τ, hτ, hτp, hτz⟩ := hfill n _ e he' p hpa hpp
    let r : (coCartesianSystems S).obj (op ⦋n + 1⦌) := ⟨_, hτ⟩
    refine ⟨⟨⟨SSet.yonedaEquiv.symm r, boundary.hom_ext fun v => ?_, ?_⟩⟩⟩
    · refine SSet.yonedaEquiv.injective ?_
      rw [boundary.ι_ι_assoc]
      refine (SSet.yonedaEquiv_naturality _ _).symm.trans ?_
      rw [SSet.yonedaEquiv.apply_symm_apply]
      exact Subtype.ext (hp E h τ hτp v)
    · rw [SSet.yonedaEquiv_symm_comp]
      exact (Equiv.symm_apply_eq _).2 hτz


end InfinityCat.Straightening
