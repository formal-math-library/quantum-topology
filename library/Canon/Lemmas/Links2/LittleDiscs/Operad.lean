import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Published2.LittleDiscs.Operad

/-!
# The action of the isometries on the little discs operad

The maps of operads `Published2.LittleDiscs.rotateOperad φ` commute with the structure map to
pointed finite sets and compose as the isometries do, so they are isomorphisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Limits

noncomputable section

namespace Published2.LittleDiscs

section

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  [ContinuousMul G] {ρ : G →* (E ≃ₗᵢ[ℝ] E)} {hρ : Continuous fun p : G × E => ρ p.1 p.2}

variable (ρ hρ) in
/-- The object `n` as a vertex of the ∞-operad of little discs. -/
def operad.vertex (n : ℕ) : (operad ρ hρ) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Operators ρ hρ)).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (n : Operators ρ hρ))

variable (ρ hρ) in
/-- An operation as an edge of the ∞-operad of little discs. -/
def operad.edge {m n : ℕ} (c : Operation E G (Fin m) (Fin n)) : (operad ρ hρ) _⦋1⦌ :=
  (CoherentNerve.ofNerve (Operators ρ hρ)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (X₀ := (m : Operators ρ hρ)) (X₁ := (n : Operators ρ hρ)) c)

/-- The vertices of the ∞-operad of little discs are the objects `n`. -/
theorem operad.bijective_vertex : Function.Bijective (operad.vertex ρ hρ) :=
  ⟨fun _ _ h => congrArg (fun v : (operad ρ hρ) _⦋0⦌ => (v.obj ⟨⟨0⟩⟩ : ℕ)) h,
    fun v => ⟨v.obj ⟨⟨0⟩⟩, CoherentNerve.vertex_ext rfl⟩⟩

theorem operad.δ_one_edge {m n : ℕ} (c : Operation E G (Fin m) (Fin n)) :
    (operad ρ hρ).δ 1 (operad.edge ρ hρ c) = operad.vertex ρ hρ m := by
  have h := SSet.δ_naturality_apply (CoherentNerve.ofNerve (Operators ρ hρ)) (1 : Fin 2)
    (ComposableArrows.mk₁ (X₀ := (m : Operators ρ hρ)) (X₁ := (n : Operators ρ hρ)) c)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

theorem operad.δ_zero_edge {m n : ℕ} (c : Operation E G (Fin m) (Fin n)) :
    (operad ρ hρ).δ 0 (operad.edge ρ hρ c) = operad.vertex ρ hρ n := by
  have h := SSet.δ_naturality_apply (CoherentNerve.ofNerve (Operators ρ hρ)) (0 : Fin 2)
    (ComposableArrows.mk₁ (X₀ := (m : Operators ρ hρ)) (X₁ := (n : Operators ρ hρ)) c)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The edges of the ∞-operad of little discs are the operations. -/
theorem operad.exists_eq_edge (e : (operad ρ hρ) _⦋1⦌) :
    ∃ (m n : ℕ) (c : Operation E G (Fin m) (Fin n)), e = operad.edge ρ hρ c :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩

theorem operad.edge_injective {m n : ℕ} :
    Function.Injective (operad.edge ρ hρ : Operation E G (Fin m) (Fin n) → _) :=
  fun _ _ h => (Arrow.mk_inj (T := Operators ρ hρ) _ _).1 (congrArg ComposableArrows.arrowEquiv
    (CoherentNerve.ofNerve_app_injective (Operators ρ hρ) _ h))

theorem operad.proj_vertex (n : ℕ) :
    (operad.proj ρ hρ).app (op ⦋0⦌) (operad.vertex ρ hρ n) = NFin.pt n :=
  ComposableArrows.ext₀ rfl

/-- The projection sends the edge of an operation to its map of pointed sets. -/
theorem operad.proj_edge {m n : ℕ} (c : Operation E G (Fin m) (Fin n)) :
    (operad.proj ρ hρ).app (op ⦋1⦌) (operad.edge ρ hρ c) =
      ComposableArrows.mk₁ (C := FinPtd.{0}) (X₀ := .of m) (X₁ := .of n) c.index :=
  (CoherentNerve.toNerveApp_ofOrderFunctor
    (Operators.isConstantOnEdges_indexFunctor ρ hρ) 1 _).trans
    (ComposableArrows.ext₁ rfl rfl (((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- Two operations are the faces of a 2-simplex whose third face is an identity exactly when they
are joined by a path in the space of operations. -/
theorem operad.exists_two_simplex_iff_joined {m n : ℕ} (c c' : Operation E G (Fin m) (Fin n)) :
    (∃ S : (operad ρ hρ) _⦋2⦌,
        (operad ρ hρ).δ 0 S = operad.edge ρ hρ (.ofEquiv (.refl (Fin n))) ∧
        (operad ρ hρ).δ 1 S = operad.edge ρ hρ c ∧ (operad ρ hρ).δ 2 S = operad.edge ρ hρ c') ↔
      Joined c c' := by
  refine (CoherentNerve.exists_two_simplex_iff
    (C := Operators ρ hρ) (X := m) (Y := n) c c').trans ?_
  have hc := Operators.homEquiv'_eq (ρ := ρ) (hρ := hρ) (m := m) (n := n) c
  have hc' := Operators.homEquiv'_eq (ρ := ρ) (hρ := hρ) (m := m) (n := n) c'
  rw [hc, hc']
  exact FactorizationHomology.exists_edge_toSSet_iff_joined
    (TopCat.of (Operation E G (Fin m) (Fin n))) c c'

variable (ρ hρ) in
/-- The structure map of the ∞-operad of little discs, carried to the universe `u`. -/
def operad.liftProj : SSet.uliftFunctor.{u, 0}.obj (operad ρ hρ) ⟶ NFin.{u} where
  app _ := ↾fun x =>
    ((operad.proj ρ hρ).app _ x.down ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _)
  naturality _ _ f := by
    ext x
    exact congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
      ((operad.proj ρ hρ).naturality_apply f x.down)

end

/-- An isomorphism over the pointed finite sets is a map of ∞-operads. -/
theorem isOperadMap_of_iso {O P : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}} (e : O ≅ P)
    (h : e.hom ≫ q = p) : IsOperadMap p q e.hom := by
  refine ⟨h, fun x hx => ⟨?_, ?_⟩⟩
  · exact (congrArg NFin.IsInertEdge (congrArg (fun g : O ⟶ NFin => g.app _ x) h)).mpr hx.1
  · refine IsCoCartesianEdge.of_isPullback (t := e.inv) (g := 𝟙 _)
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, e.inv_comp_eq, h]⟩) ?_
    exact (congrArg (fun g : O ⟶ O => IsCoCartesianEdge p (g.app _ x)) e.hom_inv_id).mpr hx.2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ ψ : E ≃ₗᵢ[ℝ] E)

/-- The functor moves the centres of the discs of an operation. -/
theorem underlying_rotateFunctor_map {m n : UnframedOperators E} (c : m ⟶ n) :
    (CoherentNerve.underlying (rotateFunctor φ)).map c = Operation.rotate φ c := by
  rw [CoherentNerve.underlying_map, Operators.homEquiv'_eq]
  refine (Operators.homEquiv'_symm_eq _).trans ?_
  rfl

/-- The functor keeps the map of pointed sets of an operation. -/
theorem indexFunctor_map_rotateFunctor {m n : UnframedOperators E} (c : m ⟶ n) :
    (Operators.indexFunctor 1 (continuous_one_apply E)).map
        ((CoherentNerve.underlying (rotateFunctor φ)).map c) =
      (Operators.indexFunctor 1 (continuous_one_apply E)).map c :=
  (congrArg Operation.index (underlying_rotateFunctor_map φ c)).trans (Operation.index_rotate φ c)

/-- The map of operads sends the edge of an operation to the edge of the moved operation. -/
theorem rotateOperad_app_edge {m n : UnframedOperators E} (c : m ⟶ n) :
    (rotateOperad φ).app _ (operad.edge 1 (continuous_one_apply E) c) =
      operad.edge 1 (continuous_one_apply E) (Operation.rotate φ c) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun g : m ⟶ n => CoherentNerve.ofOrderFunctor (CoherentNerve.down 1 ⋙
    ComposableArrows.mk₁ g)) ?_
  refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
  refine (congrArg (CoherentNerve.underlying (rotateFunctor φ)).map
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans ?_
  exact underlying_rotateFunctor_map φ _

/-- The map of operads is a map over the nerve of pointed finite sets. -/
theorem rotateOperad_proj :
    rotateOperad φ ≫ operad.proj 1 (continuous_one_apply E) =
      operad.proj 1 (continuous_one_apply E) := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  refine (congrArg (Operators.indexFunctor 1 (continuous_one_apply E)).map
    (CoherentNerve.underlying_comp_map _ _ _)).trans ?_
  exact indexFunctor_map_rotateFunctor φ _

/-- The functors compose as the isometries do. -/
theorem rotateFunctor_comp :
    (rotateFunctor φ).comp SSet (rotateFunctor ψ) = rotateFunctor (ψ * φ) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun m n => (Category.comp_id _).trans ?_
  refine (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map ?_)
  ext c
  exact Operation.rotate_rotate φ ψ c

/-- The maps of operads compose as the isometries do. -/
theorem rotateOperad_comp : rotateOperad φ ≫ rotateOperad ψ = rotateOperad (ψ * φ) := by
  ext d S
  exact congrArg (EnrichedFunctor.comp SSet S) (rotateFunctor_comp φ ψ)

/-- The identity acts as the identity. -/
theorem rotateOperad_one : rotateOperad (1 : E ≃ₗᵢ[ℝ] E) = 𝟙 _ := by
  have h : rotateFunctor (1 : E ≃ₗᵢ[ℝ] E) = EnrichedFunctor.id SSet (UnframedOperators E) := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun m n => (Category.comp_id _).trans ?_
    refine (congrArg TopCat.toSSet.map ?_).trans (TopCat.toSSet.map_id _)
    ext c
    exact Operation.rotate_one c
  ext d S
  refine (congrArg (EnrichedFunctor.comp SSet S) h).trans ?_
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
    (Category.comp_id _).trans (Category.comp_id _)

/-- The map of operads of an isometry is an isomorphism. -/
def rotateIso : operad 1 (continuous_one_apply E) ≅ operad 1 (continuous_one_apply E) where
  hom := rotateOperad φ
  inv := rotateOperad φ⁻¹
  hom_inv_id := by rw [rotateOperad_comp, inv_mul_cancel, rotateOperad_one]
  inv_hom_id := by rw [rotateOperad_comp, mul_inv_cancel, rotateOperad_one]

/-- The isometries act by maps of ∞-operads. -/
theorem isOperadMap_rotate : IsOperadMap (operad.liftProj.{u} 1 (continuous_one_apply E))
    (operad.liftProj 1 (continuous_one_apply E)) (SSet.uliftFunctor.map (rotateOperad φ)) := by
  refine isOperadMap_of_iso (SSet.uliftFunctor.mapIso (rotateIso φ)) ?_
  ext d x
  exact congrArg (fun g : operad 1 (continuous_one_apply E) ⟶ NFin => (g.app d x.down ⋙
    LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _)) (rotateOperad_proj φ)

end Published2.LittleDiscs
