/-
Extension problems along the fat wedge of a connected pointed simplicial set.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift

/-!
# The fat wedge of a connected pointed simplicial set

Let every vertex of `X` be joined to the base vertex by an edge. Restriction to the base vertex
lowers by one the dimension from which a Kan fibration lifts against boundaries, so the inclusion
of the fat wedge in `X^r` times `∂Δ[q] ⟶ Δ[q]` lifts against a fibration that lifts against the
boundaries from a dimension at most `q + r` on.

* `FusionFieldTheory.powSSet X r`: the power `X^r`.
* `FusionFieldTheory.fatWedge x r`: the tuples with an entry at the base vertex.
* `FusionFieldTheory.hasLiftingProperty_fatWedge_unionProd`: the lifting property.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {X E B : SSet.{u}}

/-- The simplices that are degenerate on one vertex. -/
def vertexSimplices (X : SSet.{u}) : X.Subcomplex where
  obj n := {s | ∃ v : X _⦋0⦌, X.map (n.unop.const ⦋0⦌ 0).op v = s}
  map {n m} θ := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v, Functor.map_comp_apply X (n.unop.const ⦋0⦌ 0).op θ v⟩

/-- The subcomplex of the degeneracies of one vertex. -/
def vertexSubcomplex (x : X _⦋0⦌) : X.Subcomplex where
  obj n := {s | X.map (n.unop.const ⦋0⦌ 0).op x = s}
  map {n m} θ := by
    rintro _ rfl
    exact Functor.map_comp_apply X (n.unop.const ⦋0⦌ 0).op θ x

/-- A map from the terminal shape at the vertex `v`, evaluated at a vertex. -/
theorem map_const_zero_self (v : X _⦋0⦌) :
    X.map ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op v = v := by
  rw [show ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

/-- A fibration that lifts against all boundaries of positive dimension lifts against the
inclusion of a vertex to which every vertex is joined. -/
theorem hasLiftingProperty_vertexSubcomplex (x : X _⦋0⦌)
    (hX : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = v) (p : E ⟶ B) [Fibration p]
    (hp : ∀ n, 1 ≤ n → HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty (vertexSubcomplex x).ι p := by
  refine ⟨fun {a b} sq => ?_⟩
  let a₀ : E _⦋0⦌ := a.app _ ⟨x, map_const_zero_self x⟩
  have ha₀ : p.app _ a₀ = b.app _ x := congrArg (fun φ : (vertexSubcomplex x : SSet.{u}) ⟶ B =>
    φ.app (op ⦋0⦌) ⟨x, map_const_zero_self x⟩) sq.w
  have hw : ∀ v : X _⦋0⦌, ∃ w : E _⦋0⦌, p.app _ w = b.app _ v ∧ (v = x → w = a₀) := by
    intro v
    by_cases hv : v = x
    · exact ⟨a₀, hv ▸ ha₀, fun _ => rfl⟩
    obtain ⟨e, he₁, he₀⟩ := hX v
    have hcomm : ∀ j : Fin 2, j ≠ 0 → SSet.yonedaEquiv.symm a₀ ≫ p =
        SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm e ≫ b := by
      intro j hj
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ha₀.trans ((congrArg (b.app _) he₁.symm).trans
        (NatTrans.naturality_apply b (SimplexCategory.δ (1 : Fin 2)).op e))
    obtain ⟨φ, hφ, hφp⟩ := SSet.horn.IsCompatible.exists_lift (n := 0) (i := (0 : Fin 2))
      (f := fun _ _ => SSet.yonedaEquiv.symm a₀) trivial p
      (SSet.yonedaEquiv.symm e ≫ b) hcomm
    refine ⟨E.δ 0 (SSet.yonedaEquiv φ), ?_, fun h => absurd h hv⟩
    refine (NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin 2)).op _).trans ?_
    have e' : p.app _ (SSet.yonedaEquiv φ) = b.app _ e := by
      rw [← SSet.yonedaEquiv_comp, hφp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [e', ← NatTrans.naturality_apply b (SimplexCategory.δ (0 : Fin 2)).op]
    exact congrArg (b.app _) he₀
  choose w hwp hwx using hw
  let first : ∀ n : SimplexCategoryᵒᵖ, n ⟶ op ⦋0⦌ := fun n => (⦋0⦌.const n.unop 0).op
  have hfirst : ∀ (n : SimplexCategoryᵒᵖ) (v : X _⦋0⦌),
      X.map (first n) (X.map (n.unop.const ⦋0⦌ 0).op v) = v := fun n v => by
    rw [← Functor.map_comp_apply, show (n.unop.const ⦋0⦌ 0).op ≫ first n = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]
  let u : (vertexSimplices X : SSet.{u}) ⟶ E :=
    { app := fun n => ↾fun s => E.map (n.unop.const ⦋0⦌ 0).op (w (X.map (first n) s.1))
      naturality := fun n m θ => by
        ext ⟨_, v, rfl⟩
        change E.map (m.unop.const ⦋0⦌ 0).op
            (w (X.map (first m) (X.map θ (X.map (n.unop.const ⦋0⦌ 0).op v)))) =
          E.map θ (E.map (n.unop.const ⦋0⦌ 0).op
            (w (X.map (first n) (X.map (n.unop.const ⦋0⦌ 0).op v))))
        rw [hfirst, ← Functor.map_comp_apply X (n.unop.const ⦋0⦌ 0).op θ,
          show (n.unop.const ⦋0⦌ 0).op ≫ θ = (m.unop.const ⦋0⦌ 0).op from
            congrArg Quiver.Hom.op (Subsingleton.elim _ _), hfirst, ← Functor.map_comp_apply,
          show (n.unop.const ⦋0⦌ 0).op ≫ θ = (m.unop.const ⦋0⦌ 0).op from
            congrArg Quiver.Hom.op (Subsingleton.elim _ _)] }
  have : HasLiftingProperty (vertexSimplices X).ι p := by
    refine hasLiftingProperty_subcomplex_of_cells _ p fun n s hs => hp n ?_
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd ⟨s.1, map_const_zero_self s.1⟩ hs
    · exact h
  have sq' : CommSq u (vertexSimplices X).ι p b := by
    refine ⟨?_⟩
    ext n ⟨_, v, rfl⟩
    change p.app n (E.map (n.unop.const ⦋0⦌ 0).op
      (w (X.map (first n) (X.map (n.unop.const ⦋0⦌ 0).op v)))) =
      b.app n (X.map (n.unop.const ⦋0⦌ 0).op v)
    rw [hfirst, NatTrans.naturality_apply p, hwp, ← NatTrans.naturality_apply b]
  refine CommSq.HasLift.mk' { l := sq'.lift, fac_left := ?_, fac_right := sq'.fac_right }
  ext n ⟨s, hs⟩
  subst hs
  have h := congrArg (fun φ => φ.app n ⟨_, ⟨x, rfl⟩⟩) sq'.fac_left
  refine h.trans ?_
  change E.map (n.unop.const ⦋0⦌ 0).op
    (w (X.map (first n) (X.map (n.unop.const ⦋0⦌ 0).op x))) = _
  rw [hfirst, hwx x rfl]
  exact (NatTrans.naturality_apply a (n.unop.const ⦋0⦌ 0).op
    (⟨x, map_const_zero_self x⟩ : (vertexSubcomplex x : SSet.{u}) _⦋0⦌)).symm

/-- Restriction to a vertex to which every vertex is joined lowers by one the dimension from
which a Kan fibration lifts against boundaries. -/
theorem LiftsFrom.restrictFib_vertex (x : X _⦋0⦌)
    (hX : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = v) {p : E ⟶ B} [Fibration p]
    {N : ℕ} (hp : LiftsFrom p N) :
    LiftsFrom (FusionFieldTheory.restrictFib (vertexSubcomplex x) p) (N - 1) := by
  intro m hm
  rw [← hasLiftingProperty_restrictFib_swap]
  refine hasLiftingProperty_vertexSubcomplex x hX _ fun n hn => ?_
  rw [← hasLiftingProperty_unionProd_iff]
  exact hp.hasLiftingProperty_unionProd n p m (by omega)

/-- The power `X^r`, with tuples as simplices. -/
def powSSet (X : SSet.{u}) (r : ℕ) : SSet.{u} where
  obj n := Fin r → X.obj n
  map θ := ↾fun f i => X.map θ (f i)
  map_id n := by
    ext f i
    exact Functor.map_id_apply X n (f i)
  map_comp θ τ := by
    ext f i
    exact Functor.map_comp_apply X θ τ (f i)

/-- The tuples with an entry at the base vertex. -/
def fatWedge (x : X _⦋0⦌) (r : ℕ) : (powSSet X r).Subcomplex where
  obj n := {f | ∃ i, f i ∈ (vertexSubcomplex x).obj n}
  map {n m} θ := by
    rintro f ⟨i, hi⟩
    exact ⟨i, (vertexSubcomplex x).map θ hi⟩

/-- The inclusion of the fat wedge in `X^r` lifts against a Kan fibration that lifts against the
boundaries from a dimension at most `r` on. -/
theorem hasLiftingProperty_fatWedge (x : X _⦋0⦌)
    (hX : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = v) (r : ℕ) :
    ∀ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {N : ℕ}, LiftsFrom p N → N ≤ r →
      HasLiftingProperty (fatWedge x r).ι p := by
  induction r with
  | zero =>
    intro E B p _ N hp hN
    let e : powSSet X 0 ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
    have : IsIso e := by
      refine ⟨⟨fun n => ↾fun _ => (Fin.elim0 : Fin 0 → X.obj n), fun n m θ => ?_⟩, ?_,
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      · ext f
        exact funext fun i => Fin.elim0 i
      · ext n f
        exact funext fun i => Fin.elim0 i
    have e' : (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).preimage e = fatWedge x 0 := by
      ext n f
      change e.app n f ∈ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).obj n ↔ _
      rw [SSet.boundary_zero]
      exact ⟨False.elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
    rw [← e']
    exact hasLiftingProperty_preimage_of_isIso _ _ p (hp 0 hN)
  | succ r ih =>
    intro E B p _ N hp hN
    let e : powSSet X (r + 1) ⟶ X ⊗ powSSet X r :=
      { app := fun n => ↾fun f => (f 0, Fin.tail f)
        naturality := fun n m θ => by
          ext f
          rfl }
    have : IsIso e := by
      refine ⟨⟨fun n => ↾fun z => Fin.cons z.1 z.2, fun n m θ => ?_⟩, ?_, ?_⟩
      · ext z
        refine funext fun i => ?_
        refine Fin.cases rfl (fun i => rfl) i
      · ext n f
        exact Fin.cons_self_tail f
      · ext n z
        · rfl
        · rfl
    have e' : (SSet.Subcomplex.unionProd (vertexSubcomplex x) (fatWedge x r)).preimage e =
        fatWedge x (r + 1) := by
      ext n f
      refine (SSet.Subcomplex.mem_unionProd_iff _ _ (e.app n f)).trans ⟨?_, ?_⟩
      · rintro (⟨i, hi⟩ | h)
        · exact ⟨i.succ, hi⟩
        · exact ⟨0, h⟩
      · rintro ⟨i, hi⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact Or.inr hi
        · exact Or.inl ⟨i, hi⟩
    rw [← e']
    refine hasLiftingProperty_preimage_of_isIso _ _ p ?_
    rw [hasLiftingProperty_unionProd_iff]
    exact ih _ (hp.restrictFib_vertex x hX) (by omega)

/-- The fat wedge of `X^r` crossed with `∂Δ[q] ⟶ Δ[q]` lifts against a Kan fibration that lifts
against the boundaries from a dimension at most `q + r` on. -/
theorem hasLiftingProperty_fatWedge_unionProd (x : X _⦋0⦌)
    (hX : ∀ v : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = v) (r q : ℕ) (p : E ⟶ B)
    [Fibration p] {N : ℕ} (hp : LiftsFrom p N) (hN : N ≤ q + r) :
    HasLiftingProperty
      (SSet.Subcomplex.unionProd (fatWedge x r) (∂Δ[q] : (Δ[q] : SSet.{u}).Subcomplex)).ι p := by
  rw [hasLiftingProperty_unionProd_iff, hasLiftingProperty_restrictFib_swap]
  refine hasLiftingProperty_fatWedge x hX r _ (N := N - q) (fun m hm => ?_) (by omega)
  rw [← hasLiftingProperty_unionProd_iff]
  exact hp.hasLiftingProperty_unionProd m p q (by omega)

end FusionFieldTheory
