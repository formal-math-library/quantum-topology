/-
The structure theorem of Bass–Serre theory.
-/
import Canon.Lemmas.Links3.BassSerre.LocalInjectivity
import Canon.Published3.BassSerre.Realisation

/-!
# The structure theorem

Let a graph of groups be realised by a group `G` that acts on a connected graph `X`.  There is a
canonical homomorphism from the fundamental group to `G`, and it is an isomorphism if and only if
`X` is a tree.

* `Published3.BassSerre.Realisation.toHom`: the homomorphism.
* `Published3.BassSerre.Realisation.bijective_toHom_iff`: the structure theorem.
* `Published3.BassSerre.QuotientLift.realisation`: the quotient graph of groups is realised by the
  action.
-/

universe u

namespace Published3.BassSerre.Realisation

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E} {G V : Type*} [Group G] [MulAction G V]
  {X : SimpleGraph V} (R : Realisation Γ T G X)

/-- The homomorphism from the fundamental group to the group that acts. -/
def toHom : FundamentalGroup Γ T →* G :=
  lift (fun v => (Subgroup.subtype _).comp (R.vertexIso v).toMonoidHom) R.γ
    (fun e c => by
      show R.γ e * (R.vertexIso _ (Γ.ω e c) : G) * (R.γ e)⁻¹ = R.vertexIso _ (Γ.α e c)
      rw [R.map_ω]
      simp [mul_assoc])
    R.γ_eq_one

@[simp]
theorem toHom_ofVertex (v : Γ.V) (g : Γ.vertexGroup v) :
    R.toHom (ofVertex T v g) = R.vertexIso v g :=
  lift_ofVertex ..

@[simp]
theorem toHom_stableLetter (e : Γ.E) : R.toHom (stableLetter T (e, true)) = R.γ e :=
  lift_stableLetter ..

/-- The group of a vertex is the stabilizer of the chosen vertex. -/
theorem exists_toHom_ofVertex {v : Γ.V} {g : G} (hg : g • R.vertex v = R.vertex v) :
    ∃ h, R.toHom (ofVertex T v h) = g := by
  obtain ⟨h, hh⟩ := (R.vertexIso v).surjective ⟨g, hg⟩
  exact ⟨h, by rw [toHom_ofVertex, hh]⟩

theorem vertex_eq {v w : Γ.V} {g h : G} (hg : g • R.vertex v = h • R.vertex w) : v = w := by
  obtain ⟨u, -, hu⟩ := R.existsUnique_vertex (g • R.vertex v)
  rw [hu v ⟨g, rfl⟩, hu w ⟨h, hg.symm⟩]

/-- The map from the vertices of the Bass–Serre tree to the vertices of `X`. -/
def toVertex (x : TreeVertex T) : V :=
  Quotient.liftOn' x.2 (fun g => R.toHom g • R.vertex x.1) fun g h hgh => by
    obtain ⟨k, hk⟩ := QuotientGroup.leftRel_apply.1 hgh
    rw [← mul_inv_cancel_left g h, ← hk, map_mul, mul_smul, toHom_ofVertex]
    exact congrArg _ (R.vertexIso x.1 k).2.symm

theorem toVertex_mk (v : Γ.V) (g : FundamentalGroup Γ T) :
    R.toVertex ⟨v, g⟩ = R.toHom g • R.vertex v :=
  rfl

theorem toVertex_smul (g : FundamentalGroup Γ T) (x : TreeVertex T) :
    R.toVertex (g • x) = R.toHom g • R.toVertex x := by
  obtain ⟨v, x⟩ := x
  induction x using QuotientGroup.induction_on with
  | H h => exact (congrArg (· • R.vertex v) (map_mul R.toHom g h)).trans (mul_smul _ _ _)

theorem toVertex_edgeTail (e : Γ.E) (g : FundamentalGroup Γ T) :
    R.toVertex (edgeTail T e g) = R.toHom g • R.vertex (Γ.tail e) :=
  rfl

theorem toVertex_edgeHead (e : Γ.E) (g : FundamentalGroup Γ T) :
    R.toVertex (edgeHead T e g) = R.toHom g • R.γ e • R.vertex (Γ.head e) := by
  rw [edgeHead, toVertex_mk, map_mul, mul_smul, toHom_stableLetter]

theorem adj_toVertex (hT : IsMaximalTree Γ.tail Γ.head T) {x y : TreeVertex T}
    (h : (tree T).Adj x y) : X.Adj (R.toVertex x) (R.toVertex y) := by
  obtain ⟨e, g, h⟩ := (tree_adj_iff hT x y).1 h
  refine (R.adj_iff _ _).2 ⟨e, R.toHom g, ?_⟩
  rw [← toVertex_edgeTail, ← toVertex_edgeHead, ← Sym2.map_mk, ← Sym2.map_mk, h]

theorem ofVertex_eq_one {v : Γ.V} {g : Γ.vertexGroup v} (h : R.toHom (ofVertex T v g) = 1) :
    ofVertex T v g = 1 := by
  rw [toHom_ofVertex, ← OneMemClass.coe_one (MulAction.stabilizer G (R.vertex v)), Subtype.coe_inj,
    MulEquiv.map_eq_one_iff] at h
  rw [h, map_one]

/-- Two edges with a common end and the same image in `X` are equal. -/
theorem mem_edgeSubgroup {e : Γ.E} {g g' : FundamentalGroup Γ T}
    (h1 : R.toVertex (edgeTail T e g) = R.toVertex (edgeTail T e g'))
    (h2 : R.toVertex (edgeHead T e g) = R.toVertex (edgeHead T e g'))
    (h : edgeTail T e g = edgeTail T e g' ∨ edgeHead T e g = edgeHead T e g') :
    g⁻¹ * g' ∈ edgeSubgroup T e := by
  rw [toVertex_edgeTail, toVertex_edgeTail, eq_comm, ← inv_smul_eq_iff, smul_smul, ← map_inv,
    ← map_mul] at h1
  rw [toVertex_edgeHead, toVertex_edgeHead, eq_comm, ← inv_smul_eq_iff, smul_smul, ← map_inv,
    ← map_mul] at h2
  obtain ⟨j, hj⟩ := R.exists_toHom_ofVertex h1
  obtain ⟨c, rfl⟩ := (R.mem_range_α e j).2 (by rw [← toHom_ofVertex, hj, h2])
  refine ⟨c, ?_⟩
  have h3 : R.toHom (g⁻¹ * g' * (ofVertex T _ (Γ.α e c))⁻¹) = 1 := by
    rw [map_mul, map_inv, hj, mul_inv_cancel]
  suffices g⁻¹ * g' * (ofVertex T _ (Γ.α e c))⁻¹ = 1 from (mul_inv_eq_one.1 this).symm
  rcases h with h | h
  · obtain ⟨k, hk⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.ext_iff.1 h).2)
    rw [← hk, ← map_inv, ← map_mul] at h3 ⊢
    exact R.ofVertex_eq_one h3
  · obtain ⟨k, hk⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.ext_iff.1 h).2)
    have h4 : g⁻¹ * g' * (ofVertex T _ (Γ.α e c))⁻¹ = stableLetter T (e, true) *
        ofVertex T _ (k * (Γ.ω e c)⁻¹) * (stableLetter T (e, true))⁻¹ := by
      rw [← stableLetter_mul, map_mul, hk]
      simp [mul_assoc]
    rw [h4, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h3
    rw [h4, R.ofVertex_eq_one h3, mul_one, mul_inv_cancel]

/-- The map from the Bass–Serre tree to `X` is injective on the neighbours of every vertex. -/
theorem eq_of_toVertex_eq (hT : IsMaximalTree Γ.tail Γ.head T) {x y z : TreeVertex T}
    (hxy : (tree T).Adj x y) (hxz : (tree T).Adj x z) (h : R.toVertex y = R.toVertex z) :
    y = z := by
  obtain ⟨e, g, hy⟩ := (tree_adj_iff hT x y).1 hxy
  obtain ⟨e', g', hz⟩ := (tree_adj_iff hT x z).1 hxz
  have h0 : s(R.toVertex (edgeTail T e g), R.toVertex (edgeHead T e g)) =
      s(R.toVertex (edgeTail T e' g'), R.toVertex (edgeHead T e' g')) := by
    rw [← Sym2.map_mk, ← Sym2.map_mk, ← hy, ← hz, Sym2.map_mk, Sym2.map_mk, h]
  obtain ⟨rfl, h1⟩ := R.edge_unique e e' ((R.toHom g')⁻¹ * R.toHom g) (by
    have := congrArg (Sym2.map ((R.toHom g')⁻¹ • ·)) h0
    simpa only [Sym2.map_mk, toVertex_edgeTail, toVertex_edgeHead, mul_smul, inv_smul_smul]
      using this)
  rw [mul_smul, inv_smul_eq_iff, ← toVertex_edgeTail, ← toVertex_edgeTail] at h1
  have h2 : R.toVertex (edgeHead T e g) = R.toVertex (edgeHead T e g') := by
    rw [h1] at h0
    exact Sym2.congr_right.1 h0
  have hne := (R.adj_toVertex hT (adj_edge hT e g')).ne
  rcases Sym2.eq_iff.1 hy with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;>
    rcases Sym2.eq_iff.1 hz with ⟨hx', rfl⟩ | ⟨hx', rfl⟩
  · exact (edge_congr (R.mem_edgeSubgroup h1 h2 (.inl (hx.symm.trans hx')))).2
  · exact absurd (h1.symm.trans (congrArg R.toVertex (hx.symm.trans hx'))) hne
  · exact absurd (h2.symm.trans (congrArg R.toVertex (hx.symm.trans hx'))) hne.symm
  · exact (edge_congr (R.mem_edgeSubgroup h1 h2 (.inr (hx.symm.trans hx')))).1

/-- The map from the Bass–Serre tree to a tree is injective. -/
theorem injective_toVertex (hT : IsMaximalTree Γ.tail Γ.head T) (hX : X.IsAcyclic) :
    Function.Injective R.toVertex :=
  injective_of_locally_injective (tree_connected hT).preconnected hX
    ⟨R.toVertex, R.adj_toVertex hT⟩ (R.eq_of_toVertex_eq hT)

/-- Every neighbour of a vertex in the image lies in the image. -/
theorem exists_toVertex_of_adj {x : TreeVertex T} {b : V} (h : X.Adj (R.toVertex x) b) :
    ∃ y, R.toVertex y = b := by
  obtain ⟨v, x⟩ := x
  induction x using QuotientGroup.induction_on with
  | H k =>
    obtain ⟨e, g, h⟩ := (R.adj_iff _ _).1 h
    rw [toVertex_mk] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · obtain rfl := R.vertex_eq h1
      obtain ⟨j, hj⟩ := R.exists_toHom_ofVertex (g := (R.toHom k)⁻¹ * g)
        (by rw [mul_smul, ← h1, inv_smul_smul])
      refine ⟨edgeHead T e (k * ofVertex T _ j), ?_⟩
      rw [toVertex_edgeHead, map_mul, hj, mul_inv_cancel_left]
    · rw [← mul_smul] at h1
      obtain rfl := R.vertex_eq h1
      obtain ⟨j, hj⟩ := R.exists_toHom_ofVertex (g := (R.toHom k)⁻¹ * (g * R.γ e))
        (by rw [mul_smul, ← h1, inv_smul_smul])
      refine ⟨edgeTail T e (k * ofVertex T _ j * (stableLetter T (e, true))⁻¹), ?_⟩
      rw [toVertex_edgeTail, map_mul, map_mul, hj, mul_inv_cancel_left, map_inv,
        toHom_stableLetter, mul_inv_cancel_right]

theorem surjective_toVertex (hX : X.Preconnected) (v : Γ.V) : Function.Surjective R.toVertex := by
  intro b
  have h := hX (R.vertex v) b
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨⟨v, (1 : FundamentalGroup Γ T)⟩, by rw [toVertex_mk, map_one, one_smul]⟩
  | tail _ h ih =>
    obtain ⟨x, rfl⟩ := ih
    exact R.exists_toVertex_of_adj h

/-- The homomorphism is surjective if the graph is connected. -/
theorem surjective_toHom (hX : X.Preconnected) (v : Γ.V) : Function.Surjective R.toHom := by
  intro g
  obtain ⟨⟨w, x⟩, hx⟩ := R.surjective_toVertex hX v (g • R.vertex v)
  induction x using QuotientGroup.induction_on with
  | H k =>
    rw [toVertex_mk] at hx
    obtain rfl := R.vertex_eq hx
    obtain ⟨j, hj⟩ := R.exists_toHom_ofVertex (g := (R.toHom k)⁻¹ * g)
      (by rw [mul_smul, ← hx, inv_smul_smul])
    exact ⟨k * ofVertex T _ j, by rw [map_mul, hj, mul_inv_cancel_left]⟩

/-- If the homomorphism from the fundamental group is an isomorphism, so is the map from the
Bass–Serre tree. -/
theorem exists_iso (hT : IsMaximalTree Γ.tail Γ.head T) (hX : X.Connected)
    (h : Function.Bijective R.toHom) : ∃ f : tree T ≃g X, ∀ x, f x = R.toVertex x := by
  obtain ⟨⟨v⟩, -, -⟩ := isMaximalTree_iff.1 hT
  have hinj : Function.Injective R.toVertex := by
    rintro ⟨v, x⟩ ⟨w, y⟩ hxy
    induction x using QuotientGroup.induction_on with
    | H k =>
      induction y using QuotientGroup.induction_on with
      | H l =>
        rw [toVertex_mk, toVertex_mk] at hxy
        obtain rfl := R.vertex_eq hxy
        obtain ⟨j, hj⟩ := R.exists_toHom_ofVertex (g := (R.toHom k)⁻¹ * R.toHom l)
          (by rw [mul_smul, ← hxy, inv_smul_smul])
        rw [← map_inv, ← map_mul] at hj
        exact Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 ⟨j, h.1 hj⟩))
  have hbij : Function.Bijective R.toVertex := ⟨hinj, R.surjective_toVertex hX.preconnected v⟩
  have hadj : ∀ x y, X.Adj (R.toVertex x) (R.toVertex y) → (tree T).Adj x y := fun x y h' => by
    obtain ⟨e, g, h'⟩ := (R.adj_iff _ _).1 h'
    obtain ⟨k, rfl⟩ := h.2 g
    rw [← toVertex_edgeTail, ← toVertex_edgeHead, ← Sym2.map_mk, ← Sym2.map_mk] at h'
    exact (tree_adj_iff hT x y).2 ⟨e, k, Sym2.map.injective hinj h'⟩
  exact ⟨⟨Equiv.ofBijective R.toVertex hbij, fun {x y} => ⟨hadj x y, R.adj_toVertex hT⟩⟩,
    fun _ => rfl⟩

/-- **The structure theorem**: for an action on a connected graph the homomorphism from the
fundamental group is an isomorphism if and only if the graph is a tree. -/
theorem bijective_toHom_iff (hT : IsMaximalTree Γ.tail Γ.head T) (hX : X.Connected) :
    Function.Bijective R.toHom ↔ X.IsTree := by
  obtain ⟨⟨v⟩, -, -⟩ := isMaximalTree_iff.1 hT
  constructor
  · intro h
    obtain ⟨f, -⟩ := R.exists_iso hT hX h
    exact f.isTree_iff.1 (tree_isTree hT)
  · intro h
    refine ⟨(injective_iff_map_eq_one _).2 fun k hk => ?_, R.surjective_toHom hX.preconnected v⟩
    have h1 : (⟨v, k⟩ : TreeVertex T) = ⟨v, (1 : FundamentalGroup Γ T)⟩ :=
      R.injective_toVertex hT h.isAcyclic (by rw [toVertex_mk, toVertex_mk, hk, map_one])
    rw [mk_eq_smul, smul_vertex_iff] at h1
    obtain ⟨j, rfl⟩ := h1
    exact R.ofVertex_eq_one hk

end Published3.BassSerre.Realisation

namespace Published3.BassSerre

variable {G Y E : Type u} {V : Type*} [Group G] [MulAction G V] {X : SimpleGraph V}
  {tail head : E → Y} {T : Set E}

/-- The quotient graph of groups is realised by the action. -/
def QuotientLift.realisation (L : QuotientLift G X tail head T) (hT : IsMaximalTree tail head T) :
    Realisation (L.graphOfGroups hT) T G X where
  vertex := L.vertex
  γ := L.γ
  existsUnique_vertex := L.existsUnique_vertex
  adj_iff := L.adj_iff
  edge_unique := L.edge_unique
  γ_eq_one := L.γ_eq_one
  vertexIso v := MulEquiv.refl _
  mem_range_α e g := by
    constructor
    · rintro ⟨c, rfl⟩
      exact c.2.2
    · exact fun h => ⟨⟨g.1, g.2, h⟩, rfl⟩
  map_ω _ _ := rfl

end Published3.BassSerre
