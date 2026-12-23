/-
Cutting stable maps along a graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Cut
import Canon.Lemmas.GromovWitten.VirtualClass.GluedIso
import Canon.Lemmas.GromovWitten.VirtualClass.GraphMap
import Canon.Lemmas.GromovWitten.VirtualClass.Unramified
import Canon.Lemmas.Homfly.FangZong.FixedPointSum
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints

/-!
# Cutting stable maps along a graph

Every stable map to the sphere without branch points on the circle `|z| = 1` is glued along a graph
from stable polar maps.

## Main results

* `GromovWitten.PolarMap.IsRoots.exists_part`: the roots of a disjoint union are roots of its parts.
* `GromovWitten.exists_graph_isGraphGlued`
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane GromovWitten.FixedMaps
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

section Parts

open PolarMap

variable {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ} {ν : Fin N → ℕ}
  {P : ∀ v, PolarMap (μ v)} {σ : (Σ v, Fin (n v)) ≃ Fin N} {hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i}

/-- The roots of a disjoint union are roots of its parts. -/
theorem PolarMap.IsRoots.exists_part {R : ℝ} {D : Fin N → ℂ → (sumCurve P σ).carrier}
    (hD : (sum P σ hσ).IsRoots R D) (hR : 1 < R) :
    ∃ D' : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier, (∀ v, (P v).IsRoots R (D' v)) ∧
      ∀ k, EqOn (D k) (sumRoots P σ D' k) (rootDisc (ν k) R) := by
  have h (v i u) : ∃ x, u ∈ rootDisc (μ v i) R → D (σ ⟨v, i⟩) u = inSum P σ v x := by
    by_cases hu : u ∈ rootDisc (μ v i) R
    · have hu' := hu
      rw [← hσ] at hu'
      have hfst : Continuous fun x : (sumCurve P σ).carrier => x.1 :=
        continuous_sigma fun w => continuous_const
      have hc := (convex_rootDisc (ν (σ ⟨v, i⟩)) R).isPreconnected.constant
        (f := fun u => (D (σ ⟨v, i⟩) u).1) (hfst.comp_continuousOn fun u hu =>
          (hD.isLocalDiffeomorphAt _ u hu).contMDiffAt.continuousAt.continuousWithinAt) hu'
            (zero_mem_rootDisc hR)
      simp only [hD.apply_zero, mark_sumCurve] at hc
      generalize D (σ ⟨v, i⟩) u = y at hc ⊢
      obtain ⟨w, x⟩ := y
      obtain rfl : w = v := hc
      exact ⟨x, fun _ => rfl⟩
    · exact ⟨(P v).curve.mark i, fun h => absurd h hu⟩
  choose D' hD' using h
  refine ⟨D', fun v => ?_, fun k u hu => ?_⟩
  · have hev {i u} (hu : u ∈ rootDisc (μ v i) R) : inSum P σ v ∘ D' v i =ᶠ[𝓝 u] D (σ ⟨v, i⟩) :=
      eventually_of_mem ((isOpen_rootDisc _ _).mem_nhds hu) fun u hu => (hD' v i u hu).symm
    exact {
      isLocalDiffeomorphAt := fun i u hu => by
        have hl := isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hD.isLocalDiffeomorphAt (σ ⟨v, i⟩) u (by rwa [hσ])) (hev hu).symm
        exact .of_comp_left ((isOpenEmbedding_inSum P σ v).isInducing.continuousAt_iff.2
          hl.contMDiffAt.continuousAt) (isLocalDiffeomorphAt_inSum P σ v _) hl
      injOn := fun i u hu u' hu' h => by
        have := hD.injOn (σ ⟨v, i⟩)
        rw [hσ] at this
        exact this hu hu' (by rw [hD' v i u hu, hD' v i u' hu', h])
      disjoint := fun i l hil => by
        refine disjoint_left.2 ?_
        rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
        refine disjoint_left.1 (hD.disjoint (i := σ ⟨v, i⟩) (j := σ ⟨v, l⟩) fun h => hil ?_)
          ⟨u, ?_, rfl⟩ ⟨u', ?_, ?_⟩
        · exact eq_of_heq (Sigma.mk.inj_iff.1 (σ.injective h)).2
        · rwa [hσ]
        · rwa [hσ]
        · rw [hD' v i u hu, hD' v l u' hu', h]
      apply_zero := fun i => injective_inSum P σ v <| by
        rw [← hD' v i 0 (zero_mem_rootDisc hR), hD.apply_zero, mark_sumCurve]
      toFun_apply := fun i u hu => by
        have := hD.toFun_apply (σ ⟨v, i⟩) u (by rwa [hσ])
        rwa [hD' v i u hu, hσ] at this
      exists_apply_eq := fun x hx => by
        obtain ⟨k, u, hu, h⟩ := hD.exists_apply_eq (inSum P σ v x) hx
        obtain ⟨⟨w, i⟩, rfl⟩ := σ.surjective k
        rw [hσ] at hu
        rw [hD' w i u hu] at h
        obtain rfl : w = v := congrArg Sigma.fst h
        exact ⟨i, u, hu, injective_inSum P σ w h⟩
      toFun_branch := fun p hp => by
        obtain ⟨q, hq⟩ : inSum P σ v ((P v).curve.branch p) ∈ (sumCurve P σ).branchSet :=
          (inSum_mem_branchSet P σ).2 (mem_range_self p)
        refine hD.toFun_branch q ?_
        rw [hq]
        exact hp }
  · obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [hσ] at hu
    rw [sumRoots_apply, hD' v i u hu]


end Parts

/-- Roots are carried along isomorphisms. -/
theorem PolarMap.IsRoots.of_isIso {n : ℕ} {μ : Fin n → ℕ} {P Q : PolarMap μ} {R : ℝ}
    {D : Fin n → ℂ → P.curve.carrier} (hD : P.IsRoots R D)
    {e : RiemannSurface.Biholomorph Q.curve.carrier P.curve.carrier} (he : Q.IsIso P e) :
    Q.IsRoots R fun i u => e.toEquiv.symm (D i u) where
  isLocalDiffeomorphAt i u hu := (hD.isLocalDiffeomorphAt i u hu).comp 𝓘(ℂ) _
    (isLocalDiffeomorphAt_biholomorph (biholSymm e) _)
  injOn i := e.toEquiv.symm.injective.comp_injOn (hD.injOn i)
  disjoint i l hil := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    exact disjoint_left.1 (hD.disjoint hil) ⟨u, hu, rfl⟩ ⟨v, hv, e.toEquiv.symm.injective h⟩
  apply_zero i := by rw [hD.apply_zero, ← he.2.1, Equiv.symm_apply_apply]
  toFun_apply i u hu := by rw [← he.2.2, Equiv.apply_symm_apply, hD.toFun_apply i u hu]
  exists_apply_eq x hx := by
    obtain ⟨i, u, hu, h⟩ := hD.exists_apply_eq (e.toEquiv x) (by rwa [he.2.2])
    exact ⟨i, u, hu, e.toEquiv.symm_apply_eq.2 h⟩
  toFun_branch p hp := by
    obtain ⟨q, hq⟩ := (FixedMaps.apply_mem_branchSet_iff he.1).2 (mem_range_self p)
    refine hD.toFun_branch q ?_
    rwa [hq, he.2.2]

/-- A connected nodal curve has a genus. -/
theorem exists_genus {n : ℕ} {C : NodalCurve n} (h : ConnectedSpace C.Glued) :
    ∃ γ : ℕ, (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        γ + Nat.card (ConnectedComponents C.carrier) := by
  obtain ⟨hne, hc⟩ := (connectedSpace_glued_iff C).1 h
  have h1 := card_connectedComponents_le_ncard_add_one (P := C.nodePairs) (finite_range _) hc
  rw [C.ncard_nodePairs_eq] at h1
  exact ⟨_ - _, (Nat.sub_add_cancel (by omega)).symm⟩

section Sides

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- Every component of a polar map has points over the disc. -/
theorem PolarMap.IsRoots.exists_mem_sphereDisc (hD : P.IsRoots R D) (hR : 1 < R)
    {A : P.curve.carrier → Bool} (hA : Continuous A) (x : P.curve.carrier) :
    ∃ y, P.toFun y ∈ sphereDisc R ∧ A y = A x := by
  rcases mem_sphereDisc_or hR (P.toFun x) with hx | hx
  · exact ⟨x, hx, rfl⟩
  · obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x hx
    have h1 : (1 : ℂ) ∈ rootDisc (μ i) R := by simp [rootDisc, hR]
    refine ⟨D i 1, ?_, by rw [hD.apply_eq_mark hR hA hu, hD.apply_eq_mark hR hA h1]⟩
    rw [hD.toFun_apply i 1 h1, sphereInv_coe_pow_mem (hD.pos hR i).ne']
    exact ⟨one_ne_zero, by rwa [inv_one]⟩

/-- The components of the two sides of a connected glued curve form a connected graph. -/
theorem IsGlued.connected_incidenceGraph (h : IsGlued f P Q R D E j k) (hR : 1 < R)
    (hD : P.IsRoots R D) (hE : Q.IsRoots R E) (hC : ConnectedSpace C.Glued) {a b : ℕ}
    {V : P.curve.carrier → Fin a} {W : Q.curve.carrier → Fin b} (hV : Continuous V)
    (hW : Continuous W) (hVs : Surjective V) (hWs : Surjective W)
    (hVn : ∀ z ∈ P.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, V x = V y)
    (hWn : ∀ z ∈ Q.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, W x = W y) :
    (incidenceGraph fun i => (V (P.curve.mark i), W (Q.curve.mark i))).Connected := by
  classical
  obtain ⟨⟨y⟩, hc⟩ := (connectedSpace_glued_iff C).1 hC
  set G := incidenceGraph fun i => (V (P.curve.mark i), W (Q.curve.mark i)) with hG
  refine (SimpleGraph.connected_iff _).2 ⟨fun v w => ?_, ?_⟩
  · have hF (i) : decide (G.Reachable v (.inl (V (P.curve.mark i)))) =
        decide (G.Reachable v (.inr (W (Q.curve.mark i)))) := by
      have hi : G.Adj (.inl (V (P.curve.mark i))) (.inr (W (Q.curve.mark i))) :=
        (SimpleGraph.fromRel_adj _ _ _).2 ⟨Sum.inl_ne_inr, .inl ⟨i, rfl, rfl⟩⟩
      exact decide_eq_decide.2 ⟨fun h => h.trans hi.reachable, fun h => h.trans hi.symm.reachable⟩
    have hA : Continuous fun x => decide (G.Reachable v (.inl (V x))) :=
      continuous_of_discreteTopology.comp hV (g := fun u => decide (G.Reachable v (.inl u)))
    have hB : Continuous fun x => decide (G.Reachable v (.inr (W x))) :=
      continuous_of_discreteTopology.comp hW (g := fun u => decide (G.Reachable v (.inr u)))
    obtain ⟨F, hFc, hFn, hFj, hFk⟩ := h.exists_of_sides hR hD hE hA hB
      (fun z hz x hx y hy => by rw [hVn z hz x hx y hy])
      (fun z hz x hx y hy => by rw [hWn z hz x hx y hy]) hF
    have hex (u) : ∃ y, F y = decide (G.Reachable v u) := by
      rcases u with u | u
      · obtain ⟨x, rfl⟩ := hVs u
        obtain ⟨y, hy, hyx⟩ := hD.exists_mem_sphereDisc hR hA x
        exact ⟨j y, (hFj y hy).trans hyx⟩
      · obtain ⟨x, rfl⟩ := hWs u
        obtain ⟨y, hy, hyx⟩ := hE.exists_mem_sphereDisc hR hB x
        exact ⟨k y, (hFk y hy).trans hyx⟩
    obtain ⟨y, hy⟩ := hex v
    obtain ⟨z, hz⟩ := hex w
    have hyz := hc F hFc hFn y z
    rw [hy, hz, decide_eq_decide] at hyz
    exact hyz.1 (.refl v)
  · rcases mem_sphereDisc_or hR (f y) with hy | hy
    · obtain ⟨x, -, -⟩ := h.bijOn_left.surjOn hy
      exact ⟨.inl (V x)⟩
    · obtain ⟨x, -, -⟩ := h.bijOn_right.surjOn hy
      exact ⟨.inr (W x)⟩

end Sides

/-- **Cutting along a graph.**  Every stable map without branch points on the circle `|z| = 1` is
glued along a graph from stable polar maps. -/
theorem exists_graph_isGraphGlued {g d : ℕ} (f : StableMap g 0 d)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → (z : OnePoint ℂ) ∉ branchPoints f.curve f.toFun) :
    ∃ (a b e : ℕ) (Γ : FixedGraph g d 0 a b e)
      (P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i) (R : ℝ)
      (D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier)
      (j : ∀ v, (P v).curve.carrier → f.curve.carrier),
      1 < R ∧ (∀ v, (P v).IsRoots R (D v)) ∧ (∀ v, (P v).IsStable (Γ.genus v)) ∧
        IsGraphGlued Γ f P R D j := by
  obtain ⟨⟨y⟩, -⟩ := (connectedSpace_glued_iff _).1 f.connected
  have : Nonempty f.curve.carrier := ⟨y⟩
  obtain ⟨R, n, μ, P, Q, D, E, j, k, hR, hD, hE, h⟩ :=
    exists_isGlued f.mdifferentiable f.toFun_node fun x ⟨z, hz, hzx⟩ =>
      f.exists_injOn_of_notMem_branchPoints (hzx ▸ hf z (mem_sphere_zero_iff_norm.1 hz))
  obtain ⟨a, V, hV, hVs, hVn, hVc⟩ := exists_components P.curve
  obtain ⟨b, W, hW, hWs, hWn, hWc⟩ := exists_components Q.curve
  have hμ : ∑ i, μ i = d := h.sum_eq hR hD f.finite_ncard_ne
  have hc := h.connected_incidenceGraph hR hD hE f.connected hV hW hVs hWs hVn hWn
  have hab := card_le_of_connected _ hc
  let ends (i : Fin n) := (V (P.curve.mark i), W (Q.curve.mark i))
  let degree (i : Fin n) : Fin (d + 1) := ⟨μ i, Nat.lt_succ_of_le
    (hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  let Γ₀ : FixedGraph (n + 1 - a - b) d 0 a b n :=
    { genus := fun _ => 0
      ends := ends
      degree := degree
      leg := finZeroElim
      connected := hc
      degree_pos := hD.pos hR
      degree_sum := hμ
      genus_eq := by
        simp only [Fin.val_zero, Finset.sum_const_zero]
        omega }
  obtain ⟨P', α, hα, hVα⟩ := P.exists_isIso_sum hV hVn (μ := fun v i => placeDegree Γ₀ (.inl v) i)
    (σ := leftSlots Γ₀) (fun v i => ends_leftSlots Γ₀ ⟨v, i⟩) (degree_leftSlots Γ₀)
  obtain ⟨Q', β, hβ, hWβ⟩ := Q.exists_isIso_sum hW hWn (μ := fun v i => placeDegree Γ₀ (.inr v) i)
    (σ := rightSlots Γ₀) (fun v i => ends_rightSlots Γ₀ ⟨v, i⟩) (degree_rightSlots Γ₀)
  obtain ⟨D', hD', hDD'⟩ := (hD.of_isIso hα).exists_part hR
  obtain ⟨E', hE', hEE'⟩ := (hE.of_isIso hβ).exists_part hR
  have h' := h.comp_isRootIso (σ := .refl _) (ζ := 1) (fun _ => rfl) (fun i => one_pow _)
    (hD.pos hR) (a := α) (D := PolarMap.sumRoots P' (leftSlots Γ₀) D')
    ⟨⟨hα.1, hα.2.2⟩, fun i u hu => by simp [← hDD' i hu]⟩ (b := β)
    (E := PolarMap.sumRoots Q' (rightSlots Γ₀) E')
    ⟨⟨hβ.1, hβ.2.2⟩, fun i u hu => by simp [← hEE' i hu]⟩
  have hP' := PolarMap.connectedSpace_part hVs hVc hα hVα
  have hQ' := PolarMap.connectedSpace_part hWs hWc hβ hWβ
  choose γ hγ using fun v => exists_genus (hP' v)
  choose δ hδ using fun v => exists_genus (hQ' v)
  have hD₀ := PolarMap.isRoots_sum (σ := leftSlots Γ₀) (degree_leftSlots Γ₀) hD'
  have hE₀ := PolarMap.isRoots_sum (σ := rightSlots Γ₀) (degree_rightSlots Γ₀) hE'
  have hg : ∑ v, γ v + ∑ v, δ v + n + 1 = g + a + b := by
    have h1 := h'.sum_genus_add_card hR hD₀ hE₀
    have h2 := h'.nodes_eq hR hD₀ hE₀
    have h3 := PolarMap.sum_genus_sumCurve P' (leftSlots Γ₀) hγ
    have h4 := PolarMap.sum_genus_sumCurve Q' (rightSlots Γ₀) hδ
    have h5 := f.genus_eq
    dsimp only [PolarMap.sum] at h1 h2
    omega
  have hγg (v) : γ v < g + 1 := by
    have := Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  have hδg (v) : δ v < g + 1 := by
    have := Finset.single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  obtain ⟨hs, hs'⟩ := (h'.stable_iff hR hD₀ hE₀).1 f.stable
  rw [PolarMap.stable_sum_iff] at hs hs'
  let Γ : FixedGraph g d 0 a b n :=
    { genus := Sum.elim (fun v => ⟨γ v, hγg v⟩) fun v => ⟨δ v, hδg v⟩
      ends := ends
      degree := degree
      leg := finZeroElim
      connected := hc
      degree_pos := hD.pos hR
      degree_sum := hμ
      genus_eq := by
        rw [Fintype.sum_sum_type]
        exact hg }
  let P₁ : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i
    | .inl v => P' v
    | .inr v => Q' v
  let D₁ : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P₁ v).curve.carrier
    | .inl v => D' v
    | .inr v => E' v
  let J : ∀ v, (P₁ v).curve.carrier → f.curve.carrier
    | .inl v => fun x => j (α.toEquiv ⟨v, x⟩)
    | .inr v => fun x => k (β.toEquiv ⟨v, x⟩)
  refine ⟨a, b, n, Γ, P₁, R, D₁, J, hR, ?_, ?_, h'⟩
  · rintro (v | v)
    exacts [hD' v, hE' v]
  · rintro (v | v)
    exacts [⟨hP' v, hγ v, hs v⟩, ⟨hQ' v, hδ v, hs' v⟩]

end GromovWitten
