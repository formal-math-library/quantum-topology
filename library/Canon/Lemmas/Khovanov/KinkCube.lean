import Canon.Topology.Knot.Khovanov.Basic
import Canon.Lemmas.Khovanov.OneCrossingCube

/-!
# The Khovanov cube of a diagram with one crossing

Two smoothings at the only crossing of a diagram, one with one circle and one with two, both equal
to the picture off a disc, make a Khovanov cube: the one edge map merges or splits the circles,
following the points off the disc.

* `Khovanov.KinkCube.exists_notMem_interior_of_isSmoothingAt`: every circle leaves the disc.
* `Khovanov.KinkCube.exists_khovanovCube_of_smoothings`: the cube.
-/

namespace Khovanov.KinkCube

open Set
open scoped TensorProduct

/-- In a smoothing at a crossing every circle reaches outside the interior of the disc. -/
theorem exists_notMem_interior_of_isSmoothingAt {D : PlaneDiagram} {x : ℝ × ℝ} {b : Bool}
    {K C : Set (ℝ × ℝ)} (h : D.IsSmoothingAt x b K C) (p : C) :
    ∃ q : C, (q : ℝ × ℝ) ∉ interior K ∧ ConnectedComponents.mk q = ConnectedComponents.mk p := by
  by_cases hp : (p : ℝ × ℝ) ∈ interior K
  · obtain ⟨-, -, -, -, -, i, s, j, t, -, y, z, γ, hγ, -, hCK, -⟩ := h
    have key : ∀ e ∈ ({1, -1} : Set SignType), range (γ e) ⊆ C → (p : ℝ × ℝ) ∈ range (γ e) →
        ∃ q : C, (q : ℝ × ℝ) ∉ interior K ∧
          ConnectedComponents.mk q = ConnectedComponents.mk p := by
      intro e he hsub hpe
      obtain ⟨δ, -, -, hy, -⟩ := (hγ e he).1
      exact ⟨⟨y e, hsub ⟨0, (γ e).source⟩⟩, hy, mk_eq_mk_of_isPreconnected
        (isPreconnected_range (γ e).continuous) hsub ⟨0, (γ e).source⟩ hpe⟩
    have hsub : range (γ 1) ∪ range (γ (-1)) ⊆ C := hCK ▸ inter_subset_left
    have hmem : (p : ℝ × ℝ) ∈ range (γ 1) ∪ range (γ (-1)) :=
      hCK ▸ ⟨p.2, interior_subset hp⟩
    rcases hmem with hpe | hpe
    · exact key 1 (by simp) (subset_union_left.trans hsub) hpe
    · exact key (-1) (by simp) (subset_union_right.trans hsub) hpe
  · exact ⟨p, hp, rfl⟩

open scoped Classical in
/-- **The cube of a diagram with one crossing.**  Let `C false` and `C true` be the two smoothings
in the disc `K` about the only crossing, equal to the picture off the disc, one with one circle
and the other with two.  They are the vertices of a Khovanov cube. -/
theorem exists_khovanovCube_of_smoothings (R : Type) [CommRing R] {D : PlaneDiagram}
    [Subsingleton D.crossingFinset] (x₀ : D.crossingFinset) {K : Set (ℝ × ℝ)}
    {C : Bool → Set (ℝ × ℝ)} (hC : ∀ b, D.IsSmoothingAt x₀.1 b K (C b))
    (hCoff : ∀ b, C b \ interior K = D.image \ interior K)
    (hcount : Nat.card (ConnectedComponents (C false)) = 1 ∧
          Nat.card (ConnectedComponents (C true)) = 2 ∨
        Nat.card (ConnectedComponents (C false)) = 2 ∧
          Nat.card (ConnectedComponents (C true)) = 1) :
    ∃ Q : D.KhovanovCube R, ∀ J, Q.cube.res J = C (J x₀) := by
  have hfin : ∀ b, Finite (ConnectedComponents (C b)) := fun b =>
    Nat.finite_of_card_ne_zero (by cases b <;> omega)
  have hX : D.crossings = {x₀.1} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨(Set.Finite.mem_toFinset _).1 x₀.2, fun p hp =>
      congrArg Subtype.val
        (Subsingleton.elim (⟨p, (Set.Finite.mem_toFinset _).2 hp⟩ : D.crossingFinset) x₀)⟩
  have hout : ∀ b, C b \ ⋃ x ∈ D.crossings, interior K =
      D.image \ ⋃ x ∈ D.crossings, interior K := fun b => by
    rw [hX, biUnion_singleton]
    exact hCoff b
  obtain ⟨Q, hdisc, hres⟩ : ∃ Q : D.ResolutionCube,
      (∀ p, Q.disc p = K) ∧ ∀ J, Q.res J = C (J x₀) := ⟨
    { disc := fun _ => K
      res := fun J => C (J x₀)
      pairwiseDisjoint := by rw [hX]; exact pairwiseDisjoint_singleton _ _
      isResolution := fun J => by
        refine ⟨fun p hp => ?_, fun _ => K, ?_, hout _, fun x hx => ?_⟩
        · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hp
          exact (Set.Finite.mem_toFinset _).1 y.2
        · rw [hX]; exact pairwiseDisjoint_singleton _ _
        · rw [hX, mem_singleton_iff] at hx
          subst hx
          have h : decide (x₀.1 ∈ D.oneResolved J) = J x₀ := by
            cases hJ : J x₀ <;> simp [PlaneDiagram.oneResolved, hJ]
          rw [h]
          exact hC _
      isSmoothingAt := fun J x => by
        rw [Subsingleton.elim x x₀]
        exact hC _
      eq_off := fun J x b => by rw [hCoff, hCoff]
      eq_image_off := fun J => hout _
      finite := fun J => hfin _ }, fun _ => rfl, fun _ => rfl⟩
  have hreach : ∀ J J' (k : ConnectedComponents (Q.res J)),
      ∃ (p : ℝ × ℝ) (hp : p ∈ Q.res J) (_ : p ∈ Q.res J'), p ∉ interior K ∧
        ConnectedComponents.mk (⟨p, hp⟩ : Q.res J) = k := by
    intro J J'
    rw [hres J, hres J']
    intro k
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨q, hq, he⟩ := exists_notMem_interior_of_isSmoothingAt (hC (J x₀)) a
    have h : (q : ℝ × ℝ) ∈ C (J' x₀) \ interior K := by
      rw [hCoff, ← hCoff (J x₀)]
      exact ⟨q.2, hq⟩
    exact ⟨q, q.2, h.1, hq, he⟩
  have hedge : ∀ J x, J x = false → ∃ g : CubeModule R Q.res J →ₗ[R]
      CubeModule R Q.res (Function.update J x true),
      IsSaddleMapAlong R (ComponentsMeetOff (Q.disc x.1)) g := by
    intro J x h
    obtain rfl : x = x₀ := Subsingleton.elim _ _
    have h1 : Nat.card (ConnectedComponents (Q.res J)) =
        Nat.card (ConnectedComponents (C false)) := by
      rw [hres J, h]
    have h2 : Nat.card (ConnectedComponents (Q.res (Function.update J x true))) =
        Nat.card (ConnectedComponents (C true)) := by
      rw [hres, Function.update_self]
    rcases hcount with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨hs, ⟨i₀⟩⟩ := Nat.card_eq_one_iff_unique.1 (h1.trans e1)
      obtain ⟨k₁⟩ : Nonempty (ConnectedComponents (Q.res (Function.update J x true))) :=
        (Nat.card_pos_iff.1 (by omega)).1
      refine ⟨_, Or.inr ⟨fun _ => i₀, fun _ => k₁, fun k => ?_, fun i => Subsingleton.elim _ _,
        ?_, rfl⟩⟩
      · obtain ⟨p, hp1, hp2, hp3, he⟩ := hreach (Function.update J x true) J k
        exact ⟨p, hp2, hp1, hdisc x ▸ hp3, Subsingleton.elim _ _, he⟩
      · simp only [← Nat.card_eq_fintype_card]
        omega
    · obtain ⟨hs, ⟨k₀⟩⟩ := Nat.card_eq_one_iff_unique.1 (h2.trans e2)
      refine ⟨_, Or.inl ⟨fun _ => k₀, fun i => ?_, fun k => ?_, ?_, rfl⟩⟩
      · obtain ⟨p, hp1, hp2, hp3, he⟩ := hreach J (Function.update J x true) i
        exact ⟨p, hp1, hp2, hdisc x ▸ hp3, he, Subsingleton.elim _ _⟩
      · obtain ⟨i⟩ : Nonempty (ConnectedComponents (Q.res J)) :=
          (Nat.card_pos_iff.1 (by omega)).1
        exact ⟨i, Subsingleton.elim _ _⟩
      · simp only [← Nat.card_eq_fintype_card]
        omega
  choose edge hedge using hedge
  exact ⟨{
    cube := Q
    edge := edge
    isSaddleMapAlong := hedge
    cubeComplex :=
      { isSaddleMap := fun J x h => by
          rcases hedge J x h with ⟨f, -, hf⟩ | ⟨f, σ, -, hf⟩
          · exact Or.inl ⟨f, hf⟩
          · exact Or.inr ⟨f, σ, hf⟩
        sign := fun _ _ => 1
        d_comp_d := differential_comp_differential_of_subsingleton R edge _ } }, hres⟩

end Khovanov.KinkCube
