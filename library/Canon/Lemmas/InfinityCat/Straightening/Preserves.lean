import Canon.Lemmas.InfinityCat.LeftStraighten.System
import Canon.Lemmas.InfinityCat.Straightening.Basic

/-!
# Systems that preserve coCartesian edges

A system of transports on a coCartesian family preserves coCartesian edges if each transport takes
an edge with coCartesian component in the fibration it starts from to a coCartesian edge.  Such
systems restrict to such systems, their points of coCartesian edges are coCartesian, and their
transports out of `0` are transports on the cube.

## Main definitions and results

* `InfinityCat.Straightening.SystemPreserves`
* `InfinityCat.Straightening.isPullback_single`
* `InfinityCat.Straightening.isCoCartesianEdge_point`
* `InfinityCat.Straightening.SystemPreserves.restrict`
* `InfinityCat.Straightening.cubeTransport`: the transport out of `0`, on the cube.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}} {n : ℕ} {e : Family (S ⊗ Δ[n])} {X : Fin (n + 1) → Over S}

/-- A system preserves coCartesian edges if all its transports do. -/
def SystemPreserves (σ : System e X) : Prop :=
  ∀ i, PreservesCoCartesian (X i).hom e.proj (σ.map i)

/-- A vertex of the simplex with parameters. -/
noncomputable def atVertex (S : SSet.{u}) (c : Fin (n + 1)) : S ⟶ S ⊗ Δ[n] :=
  lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm c))

/-- The chains that are constantly the singleton of their vertex. -/
def singleMap (X : SSet.{u}) (c : Fin (n + 1)) : X ⟶ X ⊗ out.{u} c where
  app d := ↾fun x ↦ (x, out.single c d)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The value of the vertex `c` on a simplex. -/
theorem atVertex_app (c : Fin (n + 1)) {d : SimplexCategoryᵒᵖ} (s : S.obj d) :
    (atVertex S c).app d s = (s, stdSimplex.const n c d) := by
  refine Prod.ext rfl ?_
  exact out.stdSimplex_ext fun _ ↦ rfl

/-- A system identifies each object with the part of the family over its vertex. -/
theorem isPullback_single (σ : System e X) (c : Fin (n + 1)) :
    IsPullback (singleMap (X c).left c ≫ σ.map c) (X c).hom e.proj (atVertex S c) := by
  have h : ∀ (d : SimplexCategoryᵒᵖ) (x : (X c).left.obj d),
      ((σ.map c).app d (x, out.single c d)).1 = (atVertex S c).app d ((X c).hom.app d x) :=
    fun d x ↦ by rw [σ.proj_app, out.maxMap_single, atVertex_app]
  refine IsPullback.of_forall_isPullback_app fun d ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ (h d), fun x x' hxx ↦ σ.eq_of_map_single hxx.1, fun t s hts ↦ ?_⟩
  change t.1 = (atVertex S c).app d s at hts
  rw [atVertex_app] at hts
  obtain ⟨x, hx, -⟩ := σ.existsUnique c t (congrArg Prod.snd hts)
  refine ⟨x, hx, ?_⟩
  have h₁ := congrArg (fun t : e.total.obj d ↦ t.1.1) hx
  rw [σ.proj_app] at h₁
  exact h₁.trans (congrArg Prod.fst hts)

/-- The simplex of the object at a vertex of an edge over it is coCartesian exactly when the edge
is. -/
theorem isCoCartesianEdge_point (he : IsCoCartesianFamily e) (σ : System e X) (c : Fin (n + 1))
    (t : e.total _⦋1⦌) (ht : t.1.2 = stdSimplex.const n c (op ⦋1⦌)) :
    IsCoCartesianEdge (X c).hom (σ.point c t ht) ↔ IsCoCartesianEdge e.proj t := by
  conv_rhs => rw [← σ.map_point c t ht]
  exact (isCoCartesianEdge_app_iff_of_isPullback he (isPullback_single σ c) _).symm

/-- A restriction of a system that preserves coCartesian edges preserves them. -/
theorem SystemPreserves.restrict (he : IsCoCartesianFamily e) {σ : System e X}
    (hσ : SystemPreserves σ) {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : SystemPreserves (σ.restrict θ) :=
  fun a ↦ by
    rintro ⟨x, I⟩ hx
    refine (isCoCartesianEdge_app_iff_of_isPullback he
      (isPullback_pullMap e (S ◁ SSet.stdSimplex.map θ)) _).1 ?_
    change IsCoCartesianEdge e.proj
      ((e.pullMap _).app _ ((σ.restrictMap θ a).app _ (x, I)))
    rw [σ.restrictMap_pullMap]
    exact hσ _ _ hx

/-- On the chains out of `0` the largest element is the vertex of the trace. -/
theorem maxMap_ofCube : (out.cubeIso n).inv ≫ out.maxMap 0 = cubeMax.{u} n := by
  ext d t
  refine out.stdSimplex_ext fun j ↦ ?_
  change out.maxHom ((out.ofCube n).app d t) j = vertexMax (subsetCube.chain t j)
  refine out.maxHom_eq _ ?_ fun l hl ↦ ?_
  · rw [out.mem_ofCube_iff]
    rcases (subsetCube.chain t j).eq_empty_or_nonempty with h | h
    · exact Or.inl (by rw [vertexMax, h, Finset.sup_empty]; rfl)
    · obtain ⟨a, ha, hav⟩ := Finset.exists_mem_eq_sup _ h Fin.succ
      exact Or.inr ⟨a, ha, hav.symm⟩
  · rcases (out.mem_ofCube_iff t j l).1 hl with rfl | ⟨a, ha, rfl⟩
    · exact Fin.zero_le _
    · exact Finset.le_sup (f := Fin.succ) ha

/-- The chain out of `0` of the empty trace is the singleton. -/
theorem ofCube_empty (d : SimplexCategoryᵒᵖ) :
    (out.cubeIso n).inv.app d (subsetCube.mk (fun _ ↦ ∅) fun _ _ _ ↦ subset_rfl) =
      out.single.{u} (0 : Fin (n + 1)) d :=
  out.ext fun _ ↦ by
    change insert 0 ((∅ : Finset (Fin n)).map (Fin.succEmb n)) = {0}
    simp

/-- The transport out of `0` of a system that preserves coCartesian edges, on the cube. -/
noncomputable def cubeTransport (σ : System e X) (hσ : SystemPreserves σ) :
    CubeTransport (X 0).hom e where
  map := (X 0).left ◁ (out.cubeIso n).inv ≫ σ.map 0
  map_proj := by
    rw [Category.assoc, σ.map_proj, ← maxMap_ofCube, tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc]
  preserves := (hσ 0).whiskerLeft _
  isPullback := by
    have h : lift (𝟙 (X 0).left) (SSet.const (emptyVertex n)) ≫
        (X 0).left ◁ (out.cubeIso n).inv = singleMap (X 0).left (0 : Fin (n + 1)) := by
      refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      refine Prod.ext rfl ?_
      exact (congrArg ((out.cubeIso n).inv.app d) (subsetCube.ext fun _ ↦ rfl)).trans
        (ofCube_empty d)
    rw [← Category.assoc, h]
    exact isPullback_single σ 0

end InfinityCat.Straightening
