/-
Every map to a toric threefold that the torus fixes is put together along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Decomposition
import Canon.Lemmas.GromovWitten.ToricMaps.Dissection
import Canon.Lemmas.GromovWitten.ToricMaps.Existence
import Canon.Lemmas.GromovWitten.ToricMaps.NumberedGraph

/-!
# Fixed maps to a toric threefold are put together along graphs

A map of a nodal curve to a toric threefold, which the torus fixes up to automorphisms of the curve,
is put together along a graph.  Its vertices are stable curves or points that lie over the fixed
points of triangles, and its edges are covers `z ↦ z ^ d` of the invariant curves of interior sides.

## Main results

* `GromovWitten.ToricTriangulation.exists_mapGraph`: a map that the torus fixes has a graph.
* `GromovWitten.ToricTriangulation.exists_numberedGraph`: the graph of a stable map.
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps GromovWitten.NodalMap
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- A map with contracted parts and covers has one value at a vertex. -/
theorem NodalMap.IsDissection.apply_eq_of_liesAt {n : ℕ} {A : NodalCurve n} {T : Type*}
    {f : A.carrier → T} {P : Set T} {E : Type*} {j : E → OnePoint ℂ → A.carrier}
    (hD : IsDissection f P j) {V : Vertex f P} {x y : A.carrier} (hx : LiesAt f P x V)
    (hy : LiesAt f P y V) : f y = f x :=
  hx.mem_of_mem (S := {y | f y = f x}) (fun _ hu _ _ h => h.trans hu)
    (fun _ hu _ h => (hD.apply_eq h).symm.trans hu) hy rfl

namespace ToricTriangulation

variable {X : ToricTriangulation} {n : ℕ} {A : NodalCurve n} {f : A.carrier → X.ComplexPoints}

/-- **Every fixed map is put together along a graph.** -/
theorem exists_mapGraph [ConnectedSpace A.Glued] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (A.node k).1 = f (A.node k).2) (h : IsTorusFixed f)
    (hs : ∀ x ∈ contracted f, 2 < 2 * Surface.genus (connectedComponent x) +
      (A.specialSet ∩ connectedComponent x).ncard) {g : ℕ}
    (hg : (∑ᶠ K : ConnectedComponents A.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + A.nodes + 1 =
        g + Nat.card (ConnectedComponents A.carrier)) :
    ∃ (a e : ℕ) (Γ : X.MapGraph (Fin a) (Fin e) n)
      (C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)) (i : ∀ v, (C v).carrier → A.carrier)
      (j : Fin e → OnePoint ℂ → A.carrier), Γ.order = CurveGraph.endsFirst e n ∧ Γ.IsConnected ∧
        (∑ v, Γ.genus v) + e + 1 = g + a ∧ Γ.IsAssembly C A f i j := by
  obtain ⟨e, j, side, degree, hd, hjf, hD⟩ := exists_isDissection hf hn h
  have := hD.finite_vertex
  obtain ⟨a, ⟨ν'⟩⟩ := Finite.exists_equiv_fin (NodalMap.Vertex f (range X.fixedPoint))
  let ν := ν'.symm
  obtain ⟨Γ, C, i, ho, hc, hJ, hgenus, hslot, hpiece⟩ :=
    hD.exists_isJoined hs ν (L := CurveGraph.endsFirst e n)
      (CurveGraph.ofEnds (fun _ : Unit => 0) (fun _ _ => ()) fun _ => ()).nodup_order
      (CurveGraph.ofEnds (fun _ : Unit => 0) (fun _ _ => ()) fun _ => ()).mem_order
  -- the fixed points of the vertices
  choose place hplace using fun v => show ∃ σ, ∀ x, LiesAt f (range X.fixedPoint) x (ν v) →
      f x = X.fixedPoint σ by
    obtain ⟨x, hx⟩ := exists_liesAt (ν v)
    obtain ⟨σ, hσ⟩ := hx.1
    exact ⟨σ, fun y hy => (hD.apply_eq_of_liesAt hx hy).trans hσ.symm⟩
  have hend (k) (s : Bool) :
      place (Γ.ends k s) = if s then (side k).target.1 else (side k).source.1 := by
    refine injective_fixedPoint ((hplace _ _ (hslot (.inl (k, s)))).symm.trans ((hjf k _).trans ?_))
    rw [(map_pow_eq_endPoint_iff (hd k) (s := s)).2 rfl]
    cases s
    exacts [(side k).line_zero, rfl]
  let Γ' : X.MapGraph (Fin a) (Fin e) n :=
    { Γ with
      place := place
      axis := fun k s => if s then (side k).target.2 else (side k).source.2
      degree := degree
      degree_pos := hd
      adjacent := fun k => by
        rw [hend, hend]
        exact (side k).2 }
  have hside (k) : Γ'.side k = side k := Subtype.ext (Prod.ext (Prod.ext (hend k false) rfl)
    (Prod.ext (hend k true) rfl))
  refine ⟨a, e, Γ', C, i, j, ho, hc, ?_,
    { hJ with
      apply_curve := fun v hv x => hplace v _ (hpiece v hv x).2
      apply_cover := fun k z => ?_ }⟩
  · have h1 := hD.genus_eq ν hg
    rw [Fintype.card_fin, Fintype.card_fin] at h1
    exact (congrArg (· + e + 1) (Finset.sum_congr rfl fun v _ => hgenus v)).trans h1
  · rw [MapGraph.coverMap, hside]
    exact hjf k z

/-- **Every stable map that the torus fixes is put together along a numbered graph.** -/
theorem exists_numberedGraph {g : ℕ} {β : ℤ × ℤ →₀ ℤ} (f : X.StableMap g n β)
    (hf : f.toModuli ∈ X.fixedLocus g n β) :
    ∃ (Γ : ToricMaps.NumberedGraph X g n β)
      (C : ∀ v, StableNodalCurve (Γ.graph.genus v) (Γ.graph.numPoints v))
      (i : ∀ v, (C v).carrier → f.curve.carrier) (j : Fin Γ.e → OnePoint ℂ → f.curve.carrier),
      Γ.graph.IsAssembly C f.curve f.toFun i j := by
  have := f.connected
  obtain ⟨a, e, Γ, C, i, j, ho, hc, hg, hA⟩ := exists_mapGraph f.mdifferentiable f.toFun_node
    (fun s hs => toModuli_mem_fixedLocus.1 hf ⟨s, hs⟩) f.stable f.genus_eq
  have hx := hA.exists_apply_eq (Quot.exists_rep (Classical.arbitrary f.curve.Glued)).choose
  refine ⟨⟨Γ, ho, ?_, hc, hg, (existsUnique_hasClass f.mdifferentiable.continuous).unique
    hA.hasClass f.hasClass, ?_⟩, C, i, j, hA⟩
  · obtain ⟨v, -, -⟩ | ⟨k, -, -⟩ := hx
    exacts [v.pos, (Γ.ends k false).pos]
  · rintro rfl
    obtain ⟨v, hv, -⟩ | ⟨k, -, -⟩ := hx
    · have hv' := hc.eq_of_isEmpty (w := v)
      have h1 : a = 1 := by simpa using Fintype.card_eq_one_iff.2 ⟨v, hv'⟩
      have h2 := Fintype.sum_eq_single (f := Γ.genus) v fun w hw => absurd (hv' w) hw
      have h3 : (Γ.slots v).length ≤ n := by
        simpa using (CurveGraph.nodup_slots.subperm fun x _ => show x ∈
          (List.finRange n).map Sum.inr from x.rec (fun s => s.1.elim0) fun y => by simp).length_le
      rw [CurveGraph.IsPoint] at hv
      omega
    · exact k.elim0

end ToricTriangulation

end GromovWitten
