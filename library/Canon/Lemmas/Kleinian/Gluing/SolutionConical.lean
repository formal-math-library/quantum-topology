/-
The representation given by a solution of a gluing problem is geometrically finite.
-/
import Canon.Lemmas.Kleinian.FiniteArea.Disc
import Canon.Lemmas.Kleinian.GeometricallyFinite.MapOn
import Canon.Lemmas.Kleinian.GeometricallyFinite.TreeIsometries
import Canon.Lemmas.Kleinian.Gluing.DomainComplement
import Canon.Lemmas.Kleinian.Gluing.TreeRepresentation

/-!
# Geometric finiteness of the group given by a solution

Let a solution of gluing data give a representation of a group acting on a tree.  If on the
complement of the domain of each group every point is radial or bounded parabolic for it, and the
stabiliser of each disc is geometrically finite on its boundary, then every point of the sphere is
radial or bounded parabolic on the whole sphere for the represented group.

## Main results

* `Kleinian.Gluing.GluingData.IsTreeModel.radial_or_boundedParabolic`: the theorem.
* `Kleinian.Gluing.GluingData.IsTreeModel.radial_or_boundedParabolic_of_isValid`: with the
  stabilisers of the discs geometrically finite by finite area.
-/

open Set Matrix KleinMaskitCombination Hyperbolic
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A conjugation of orientation-preserving isometries is one of their matrices. -/
theorem exists_mem_comap_moebius
    {G G' : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (Ψ : OnePoint ℂ → OnePoint ℂ) {Λ : Set (OnePoint ℂ)}
    (h : ∀ g ∈ G, g ∈ orientationPreserving → ∃ g' ∈ G', g' ∈ orientationPreserving ∧
      ∀ y ∈ Λ, sphereMap g' (Ψ y) = Ψ (sphereMap g y))
    {γ : SL(2, ℂ)} (hγ : γ ∈ G.comap moebius) :
    ∃ γ' ∈ G'.comap moebius, ∀ y ∈ Λ, moebiusAtInfinity γ' (Ψ y) = Ψ (moebiusAtInfinity γ y) := by
  obtain ⟨_, hg', ⟨γ', rfl⟩, he⟩ := h _ hγ ⟨γ, rfl⟩
  refine ⟨γ', hg', fun y hy => ?_⟩
  rw [← sphereMap_moebius, ← sphereMap_moebius, he y hy]

namespace GluingData.IsTreeModel

variable {I J W V : Type*} {𝒢 : GluingData I J} [Group W] [MulAction W V] {T : SimpleGraph V}
  {ι : ∀ i, 𝒢.G i →* W} {t : J → W} {v : I → V} {N : Subgroup W}

/-- **The group given by a solution is geometrically finite.** -/
theorem radial_or_boundedParabolic [Finite J] (hM : 𝒢.IsTreeModel T ι t v N)
    (hC : IsComplete 𝒢 T ι t v) (hv : 𝒢.IsValid) (sol : 𝒢.Solution)
    {φ : W →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    {cj : I → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {D : V → V → Set (OnePoint ℂ)} [DiscreteTopology (φ.range.comap moebius)]
    (hstab : ∀ i g, φ (ι i g) = cj i * sol.ρ i g * (cj i)⁻¹)
    (hmove : ∀ j, φ (t j)⁻¹ =
      cj (𝒢.piece j) * sol.s (𝒢.τ j) * (cj (𝒢.piece (𝒢.τ j)))⁻¹)
    (hP : letI := sphereAction; IsTreePairing T φ D)
    (hD : ∀ j, D (v (𝒢.piece j)) ((t j)⁻¹ • v (𝒢.piece (𝒢.τ j))) =
      sphereMap (cj (𝒢.piece j)) '' (sol.ψ (𝒢.piece j) '' 𝒢.U j))
    (hlimit : ∀ i, ∀ a ∈ (𝒢.domain i)ᶜ, IsRadialPoint ((𝒢.G i).comap moebius) a ∨
      IsBoundedParabolicPoint ((𝒢.G i).comap moebius) (𝒢.domain i)ᶜ a)
    (hedges : ∀ j, ∃ X,
      IsGeometricallyFiniteOn ((𝒢.stab j).comap moebius) (frontier (𝒢.U j)) X)
    (a : OnePoint ℂ) :
    IsRadialPoint (φ.range.comap moebius) a ∨
      IsBoundedParabolicPoint (φ.range.comap moebius) Set.univ a := by
  let := sphereAction
  let Ψ : W → I → OnePoint ℂ ≃ₜ OnePoint ℂ := fun w i =>
    (sol.ψ i).trans (sphereHomeomorph (φ w * cj i))
  have hΨ : ∀ w i x, Ψ w i x = sphereMap (φ w * cj i) (sol.ψ i x) := fun _ _ _ => rfl
  have hconj : ∀ w i (g : 𝒢.G i), ∀ y ∈ (𝒢.domain i)ᶜ,
      sphereMap (φ (w * ι i g * w⁻¹)) (Ψ w i y) = Ψ w i (sphereMap (g : _) y) :=
    fun w i g y hy => by
    rw [hΨ, hΨ, sol.conj i g y hy, ← sphereMap_mul, ← sphereMap_mul, map_mul, map_mul, map_inv,
      hstab]
    congr 1
    group
  have hor : ∀ w i (g : 𝒢.G i),
      (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ orientationPreserving →
      φ (w * ι i g * w⁻¹) ∈ orientationPreserving := fun w i g hg => by
    rw [← orientationSign_eq_one_iff, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
      mul_right_comm, mul_inv_cancel, one_mul, hstab, map_mul, map_mul, map_inv, mul_right_comm,
      mul_inv_cancel, one_mul, orientationSign_eq_one_iff, sol.orientation]
    exact hg
  have hΨimage : ∀ w i (A : Set (OnePoint ℂ)),
      Ψ w i '' A = sphereMap (φ w * cj i) '' (sol.ψ i '' A) := fun w i A => by
    rw [image_image]
    rfl
  have hconjU : ∀ w j (g : 𝒢.G (𝒢.piece j)),
      sphereMap (φ (w * ι (𝒢.piece j) g * w⁻¹)) '' (Ψ w (𝒢.piece j) '' 𝒢.U j) =
        Ψ w (𝒢.piece j) '' (sphereMap (g : _) '' 𝒢.U j) := fun w j g => by
    rw [hΨimage, hΨimage, ← sol.image_conj, ← image_sphereMap_mul, ← image_sphereMap_mul,
      map_mul, map_mul, map_inv, hstab]
    congr 2
    group
  -- the sets of the edges
  have hedge : ∀ w j, D (w • v (𝒢.piece j)) (w • (t j)⁻¹ • v (𝒢.piece (𝒢.τ j))) =
      Ψ w (𝒢.piece j) '' 𝒢.U j := fun w j => by
    rw [← sphereMap_image_eq_of_isTreePairing hP w (hM.adj j), hD, image_image, image_image]
    exact image_congr fun x _ => (sphereMap_mul _ _ _).symm
  have hrep : ∀ x y, T.Adj x y → ∃ j w, w • v (𝒢.piece j) = x ∧
      w • (t j)⁻¹ • v (𝒢.piece (𝒢.τ j)) = y ∧ D x y = Ψ w (𝒢.piece j) '' 𝒢.U j := fun x y h => by
    obtain ⟨j, w, hx, hy⟩ := hC.exists_edge x y h
    exact ⟨j, w, hx, hy, by rw [← hx, ← hy, hedge]⟩
  have hcompl : ∀ {x y}, T.Adj x y → D y x = (closure (D x y))ᶜ := fun {x y} h => by
    obtain ⟨j, w, hx, hy, he⟩ := hrep x y h
    have hback : (w * (t j)⁻¹) • (t (𝒢.τ j))⁻¹ • v (𝒢.piece (𝒢.τ (𝒢.τ j))) = x := by
      rw [hM.t_τ, inv_inv, hv.τ_τ, mul_smul, inv_smul_smul, hx]
    have h' := hedge (w * (t j)⁻¹) (𝒢.τ j)
    rw [hback, mul_smul, hy] at h'
    rw [h', he, ← Homeomorph.image_closure, ← Homeomorph.image_compl, hΨimage, hΨimage]
    have hs := sol.s_image (𝒢.τ j)
    rw [hv.τ_τ, ← Homeomorph.image_closure, ← Homeomorph.image_compl] at hs
    rw [map_mul, hmove, ← hs, ← image_sphereMap_mul]
    congr 2
    group
  have hconn : ∀ {x y}, T.Adj x y → IsConnected (D x y) := fun {x y} h => by
    obtain ⟨j, w, -, -, he⟩ := hrep x y h
    exact he ▸ (hv.isJordanDisc j).isConnected.image _ (Ψ w _).continuous.continuousOn
  -- the sets left over at the vertices
  have hleft : ∀ w i, {b | ∀ y, T.Adj (w • v i) y → b ∉ D (w • v i) y} =
      Ψ w i '' (𝒢.domain i)ᶜ := by
    intro w i
    ext b
    obtain ⟨c, rfl⟩ := (Ψ w i).surjective b
    rw [(Ψ w i).injective.mem_set_image, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h hc
      simp only [GluingData.domain, mem_iUnion] at hc
      obtain ⟨j, rfl, g, hg, d, hd, rfl⟩ := hc
      set u := w * ι (𝒢.piece j) ⟨g, hg⟩
      have hu : u • v (𝒢.piece j) = w • v (𝒢.piece j) := by rw [mul_smul, hM.smul_vertex]
      have hadj := hM.adj_smul u (hM.adj j)
      rw [hu] at hadj
      refine h _ hadj ?_
      rw [← hu, hedge]
      have hm := mem_image_of_mem (Ψ w (𝒢.piece j)) (mem_image_of_mem (sphereMap g) hd)
      rw [show sphereMap g '' 𝒢.U j = sphereMap
        ((⟨g, hg⟩ : 𝒢.G (𝒢.piece j)) : _) '' 𝒢.U j from rfl, ← hconjU w j ⟨g, hg⟩] at hm
      rw [hΨimage, ← image_sphereMap_mul] at hm
      rw [hΨimage]
      convert hm using 3
      simp only [u, map_mul, map_inv]
      group
    · rintro hc y hy hmem
      obtain ⟨j, u, hu, -, he⟩ := hrep _ _ hy
      obtain rfl := hC.eq_of_smul_eq (𝒢.piece j) i (w⁻¹ * u) (by rw [mul_smul, hu, inv_smul_smul])
      obtain ⟨g, hg⟩ := hC.exists_eq _ (w⁻¹ * u) (by rw [mul_smul, hu, inv_smul_smul])
      rw [he, show u = w * ι _ g by rw [hg, mul_inv_cancel_left], hΨimage] at hmem
      have hm : Ψ w (𝒢.piece j) c ∈
          Ψ w (𝒢.piece j) '' (sphereMap (g : _) '' 𝒢.U j) := by
        rw [← hconjU, hΨimage, ← image_sphereMap_mul]
        convert hmem using 3
        simp only [map_mul, map_inv]
        group
      obtain ⟨d, hd, rfl⟩ := (Ψ w _).injective.mem_set_image.1 hm
      refine hc ?_
      simp only [GluingData.domain, mem_iUnion]
      exact ⟨j, rfl, g, g.2, d, hd, rfl⟩
  have hclosed : ∀ i, IsClosed (𝒢.domain i)ᶜ := fun i => by
    refine (isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun g =>
      isOpen_iUnion fun _ => ?_).isClosed_compl
    exact (sphereHomeomorph g).isOpenMap _ (hv.isJordanDisc j).isOpen
  have hinv : ∀ i, ∀ γ ∈ (𝒢.G i).comap moebius,
      MapsTo (moebiusAtInfinity γ) (𝒢.domain i)ᶜ (𝒢.domain i)ᶜ := fun i γ hγ x hx hmem => hx (by
    have := 𝒢.sphereMap_mem_domain (inv_mem hγ) hmem
    rwa [← map_inv, sphereMap_moebius, moebiusAtInfinity_inv_apply] at this)
  have hthree : ∀ {Λ : Set (OnePoint ℂ)}, (∃ p q r, p ∈ Λ ∧ q ∈ Λ ∧ r ∈ Λ ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) →
      ∀ x, ∃ y ∈ Λ, ∃ z ∈ Λ, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
    rintro Λ ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ x
    by_cases hpx : p = x
    · exact ⟨q, hq, r, hr, fun h => hpq (hpx.trans h.symm), fun h => hpr (hpx.trans h.symm), hqr⟩
    by_cases hqx : q = x
    · exact ⟨p, hp, r, hr, hpx, fun h => hqr (hqx.trans h.symm), hpr⟩
    · exact ⟨p, hp, q, hq, hpx, hqx, hpq⟩
  have hmany : ∀ i, ∀ x, ∃ y ∈ (𝒢.domain i)ᶜ, ∃ z ∈ (𝒢.domain i)ᶜ, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
    refine fun i => hthree ?_
    by_cases hi : ∃ j, 𝒢.piece j = i
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨p, q, r, hp, hq, hr, h⟩ := (hv.isJordanDisc j).exists_three_mem_frontier
      exact ⟨p, q, r, hv.frontier_subset j hp, hv.frontier_subset j hq, hv.frontier_subset j hr, h⟩
    · have hnot : ∀ x, x ∈ (𝒢.domain i)ᶜ := fun x hx => hi (by
        simp only [GluingData.domain, mem_iUnion] at hx
        obtain ⟨j, hj, -⟩ := hx
        exact ⟨j, hj⟩)
      exact ⟨((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty, hnot _, hnot _, hnot _,
        by simp, by simp, by simp⟩
  cases nonempty_fintype J
  refine radial_or_boundedParabolic_of_isometries hP hconn hcompl (fun x b hb => ?_)
    (E := Set.range fun j => (v (𝒢.piece j), (t j)⁻¹ • v (𝒢.piece (𝒢.τ j)))) (Set.finite_range _)
    (by rintro _ ⟨j, rfl⟩; exact hM.adj j) (fun x y h => ?_) (fun x y h => ?_) a
  · -- the vertices
    obtain ⟨i, w, rfl⟩ := hC.exists_vert x
    have hb' : b ∈ {b | ∀ y, T.Adj (w • v i) y → b ∉ D (w • v i) y} := hb
    rw [hleft] at hb' ⊢
    obtain ⟨c, hc, rfl⟩ := hb'
    have hmap : ∀ γ ∈ (𝒢.G i).comap moebius,
        ∃ γ' ∈ ((MulAction.stabilizer W (w • v i)).map φ).comap moebius,
          ∀ y ∈ (𝒢.domain i)ᶜ,
            moebiusAtInfinity γ' (Ψ w i y) = Ψ w i (moebiusAtInfinity γ y) := fun γ hγ =>
      exists_mem_comap_moebius (G := 𝒢.G i)
        (G' := (MulAction.stabilizer W (w • v i)).map φ) (Ψ w i) (fun g hg hgo =>
          ⟨φ (w * ι i ⟨g, hg⟩ * w⁻¹),
        ⟨_, by simp [MulAction.mem_stabilizer_iff, mul_smul, hM.smul_vertex], rfl⟩,
        hor w i ⟨g, hg⟩ hgo, hconj w i ⟨g, hg⟩⟩) hγ
    exact (hlimit i c hc).imp
      (·.mapOn (Ψ w i).continuous.continuousOn (Ψ w i).injective.injOn (hclosed i) (hinv i) hmap
        (hmany i) hc)
      (·.mapOn (Ψ w i).continuous.continuousOn (Ψ w i).injective.injOn (hclosed i) (hinv i) hmap
        (hmany i) hc)
  · obtain ⟨j, w, hx, hy, -⟩ := hrep x y h
    exact ⟨_, ⟨j, rfl⟩, w, Prod.ext hx hy⟩
  · -- the edges
    obtain ⟨j, w, -, -, he⟩ := hrep x y h
    obtain ⟨X, hX⟩ := hedges j
    have hfinv : ∀ γ ∈ (𝒢.stab j).comap moebius,
        MapsTo (moebiusAtInfinity γ) (frontier (𝒢.U j)) (frontier (𝒢.U j)) := fun γ hγ z hz => by
      have hU : moebiusAtInfinity γ '' 𝒢.U j = 𝒢.U j :=
        (image_congr fun d _ => (sphereMap_moebius γ d).symm).trans (mem_setStabiliser.1 hγ.2)
      exact image_frontier_eq hU ▸ ⟨z, hz, rfl⟩
    refine ⟨Ψ w (𝒢.piece j) '' (X ∩ frontier (𝒢.U j)), ?_⟩
    rw [he, ← Homeomorph.image_frontier]
    refine (hX.inter fun γ hγ z hz => hfinv γ hγ hz).mapOn (Ψ w _).continuous.continuousOn
      (Ψ w _).injective.injOn isClosed_frontier hfinv (fun γ hγ => exists_mem_comap_moebius
        (G := 𝒢.stab j) (G' := φ.range ⊓ setStabiliser (Ψ w (𝒢.piece j) '' 𝒢.U j))
        (Ψ w (𝒢.piece j)) (fun g hg hgo => ⟨φ (w * ι (𝒢.piece j) ⟨g, hg.1⟩ * w⁻¹),
          ⟨⟨_, rfl⟩, ?_⟩, hor w _ ⟨g, hg.1⟩ hgo,
          fun d hd => hconj w _ ⟨g, hg.1⟩ d (hv.frontier_subset j hd)⟩) hγ)
      (hthree (hv.isJordanDisc j).exists_three_mem_frontier) inter_subset_right
    show sphereMap _ '' _ = _
    rw [hconjU]
    exact congrArg (Ψ w (𝒢.piece j) '' ·) (mem_setStabiliser.1 hg.2)

/-- **The group given by a solution is geometrically finite**, the stabilisers of the discs being
so by finite area. -/
theorem radial_or_boundedParabolic_of_isValid [Finite J] (hM : 𝒢.IsTreeModel T ι t v N)
    (hC : IsComplete 𝒢 T ι t v) (hv : 𝒢.IsValid) (sol : 𝒢.Solution)
    {φ : W →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    {cj : I → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {D : V → V → Set (OnePoint ℂ)} [DiscreteTopology (φ.range.comap moebius)]
    (hstab : ∀ i g, φ (ι i g) = cj i * sol.ρ i g * (cj i)⁻¹)
    (hmove : ∀ j, φ (t j)⁻¹ =
      cj (𝒢.piece j) * sol.s (𝒢.τ j) * (cj (𝒢.piece (𝒢.τ j)))⁻¹)
    (hP : letI := sphereAction; IsTreePairing T φ D)
    (hD : ∀ j, D (v (𝒢.piece j)) ((t j)⁻¹ • v (𝒢.piece (𝒢.τ j))) =
      sphereMap (cj (𝒢.piece j)) '' (sol.ψ (𝒢.piece j) '' 𝒢.U j))
    (hlimit : ∀ i, ∀ a ∈ (𝒢.domain i)ᶜ, IsRadialPoint ((𝒢.G i).comap moebius) a ∨
      IsBoundedParabolicPoint ((𝒢.G i).comap moebius) (𝒢.domain i)ᶜ a)
    (a : OnePoint ℂ) :
    IsRadialPoint (φ.range.comap moebius) a ∨
      IsBoundedParabolicPoint (φ.range.comap moebius) Set.univ a :=
  hM.radial_or_boundedParabolic hC hv sol hstab hmove hP hD hlimit
    (fun j => (hv.exists_isGeometricallyFiniteOn_frontier j).imp fun _ h => h.2) a

end GluingData.IsTreeModel

end Kleinian.Gluing
