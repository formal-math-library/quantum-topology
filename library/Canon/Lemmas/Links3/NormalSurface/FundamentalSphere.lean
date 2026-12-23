/-
Almost normal spheres and Haken sums in terms of piece coordinates.
-/
import Canon.Lemmas.Links3.NormalSurface.MatchingEquations
import Canon.Lemmas.NormalSurface.Gluing.Parts
import Canon.Lemmas.NormalSurface.Gluing.PieceSurfaces
import Canon.Lemmas.NormalSurface.Gluing.Realisation
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.Surface.Homogeneous
import Canon.Published3.NormalSurface.FundamentalSolution

/-!
# Almost normal spheres and Haken sums in coordinates

* `Published3.FundamentalSphere.isOctagonal_iff`: the coordinates of the surfaces with one octagon.
* `Published3.FundamentalSphere.nonempty_homeomorph_sphere_iff`: a surface is a sphere if it is
  connected with Euler characteristic two.
* `Published3.FundamentalSphere.exists_surface`, `Published3.FundamentalSphere.exists_sphere`:
  solutions of the matching equations are realised by surfaces and spheres.
* `Published3.FundamentalSphere.forall_ne_add_iff`: a surface with one octagon is no Haken sum if
  its coordinates belong to the minimal Hilbert basis.
-/

open Set Matrix Metric TetrahedralGluing NormalSurface
open Published3.NormalSurface (IsOctagonal IsHilbertBasisElement eulerCharacteristic
  matchingEquations solves_iff_arcSum)

namespace Published3.FundamentalSphere

/-- Finitely many disjoint normal discs. -/
theorem isNormalPieces_iUnion {ι : Type*} [Finite ι] {D : ι → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ i, IsNormalDisc (D i)) (hdisj : Pairwise fun i j => Disjoint (D i) (D j)) :
    IsNormalPieces (⋃ i, D i) := by
  refine ⟨range D, finite_range D, ?_, forall_mem_range.2 hD, sUnion_range D⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact hdisj fun e => hne (e ▸ rfl)

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ}

/-- Without octagons a surface is normal. -/
theorem isNormalSurface (h : g.HasPieceCoordinates S x) (hx : ∀ t k, 7 ≤ k → x (t, k) = 0) :
    g.IsNormalSurface S := fun t => by
  obtain ⟨D, hD, hdisj, hS⟩ := h t
  exact hS ▸ isNormalPieces_iUnion (fun p => isNormalDisc_of_isPieceOfType
    (not_le.1 fun h' => p.2.pos.ne' (hx t p.1 h')) (hD p)) hdisj

variable [Fintype τ]

/-- **The surfaces with one octagon** are those with octagonal coordinates. -/
theorem isOctagonal_iff (h : g.HasPieceCoordinates S x) :
    IsOctagonal x ↔ g.IsOctagonalAlmostNormalSurface S := by
  classical
  constructor
  · rintro ⟨h1, -⟩
    have hO : Fintype.card (Σ t : τ, Σ k : {k : Fin 10 // 7 ≤ k}, Fin (x (t, k))) = 1 := by
      rw [← h1]
      simp only [Fintype.card_sigma, Fintype.card_fin]
      exact Finset.sum_congr rfl fun t _ =>
        (Finset.sum_subtype _ (by simp) fun k => x (t, k)).symm
    obtain ⟨⟨t₀, k₀, i₀⟩, huniq⟩ := Fintype.card_eq_one_iff.1 hO
    have hlt : ∀ t (p : Σ k : Fin 10, Fin (x (t, k))),
        7 ≤ p.1 → (⟨t, p⟩ : Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) = ⟨t₀, k₀, i₀⟩ := by
      intro t p hp
      exact congrArg (fun q : Σ t : τ, Σ k : {k : Fin 10 // 7 ≤ k}, Fin (x (t, k)) =>
        (⟨q.1, q.2.1, q.2.2⟩ : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)))) (huniq ⟨t, ⟨p.1, hp⟩, p.2⟩)
    obtain ⟨D, hD, hdisj, hS⟩ := h t₀
    let p₀ : Σ k : Fin 10, Fin (x (t₀, k)) := ⟨k₀, i₀⟩
    refine ⟨t₀, D p₀, ⋃ p : {p // p ≠ p₀}, D p, isOctagon_of_isPieceOfType k₀.2 (hD p₀),
      isNormalPieces_iUnion (fun p => ?_) fun p q hpq => hdisj (Subtype.val_injective.ne hpq),
      disjoint_iUnion_right.2 fun p => hdisj p.2.symm, ?_, fun t ht => ?_⟩
    · refine isNormalDisc_of_isPieceOfType (not_le.1 fun h' => p.2 ?_) (hD p)
      exact eq_of_heq (Sigma.mk.inj (hlt t₀ p h')).2
    · rw [hS]
      ext y
      simp only [mem_iUnion, mem_union, Subtype.exists, exists_prop]
      refine ⟨fun ⟨p, hp⟩ => ?_, fun hy => hy.elim (fun hy => ⟨_, hy⟩) fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩
      rcases eq_or_ne p p₀ with rfl | hne
      exacts [Or.inl hp, Or.inr ⟨p, hne, hp⟩]
    · obtain ⟨D, hD, hdisj, hS⟩ := h t
      exact hS ▸ isNormalPieces_iUnion (fun p => isNormalDisc_of_isPieceOfType
        (not_le.1 fun h' => ht (congrArg Sigma.fst (hlt t p h'))) (hD p)) hdisj
  · intro hS
    obtain ⟨y, hy, h1⟩ := hS.exists_hasPieceCoordinates g
    obtain rfl := HasPieceCoordinates.unique g hy h
    have h7 : ∀ t, ∑ k with 7 ≤ k, y (t, k) = ∑ k : Fin 3, y (t, k.natAdd 7) := fun t => by
      rw [show ({k | 7 ≤ k} : Finset (Fin 10)) = {7, 8, 9} by decide, Fin.sum_univ_three]
      simp [add_assoc]
    refine ⟨(Finset.sum_congr rfl fun t _ => h7 t).trans h1, fun t k l hk hl hxk hxl => ?_⟩
    by_contra hkl
    have := h.isCompatible g (fun t => h1 ▸ Finset.single_le_sum
      (f := fun t => ∑ k : Fin 3, y (t, k.natAdd 7)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)) t k l hk hl hkl
    tauto

/-- Octagonal coordinates have at most one octagon in a tetrahedron. -/
theorem octagons_le_one (hx : IsOctagonal x) (t : τ) : ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1 := by
  refine le_trans ?_ (hx.1 ▸ Finset.single_le_sum (f := fun t => ∑ k with 7 ≤ k, x (t, k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  rw [show ({k | 7 ≤ k} : Finset (Fin 10)) = {7, 8, 9} by decide, Fin.sum_univ_three]
  simp [add_assoc]

/-- The link of a vertex has no octagon. -/
theorem not_isOctagonal_linkCoordinates {v : g.space} : ¬ IsOctagonal (g.linkCoordinates v) := by
  rintro ⟨h, -⟩
  rw [Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun k hk => dif_neg (not_lt.2
    (le_trans (by norm_num) (Fin.le_def.1 (Finset.mem_filter.1 hk).2)))] at h
  exact zero_ne_one h

/-- The pieces of a connected surface are joined through shared arcs. -/
theorem isConnectedCoordinates (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) (hS : IsConnected S) :
    g.IsConnectedCoordinates x := by
  have := g.t2Space_space
  have := isConnected_iff_connectedSpace.1 hS
  obtain ⟨P, -, -, hadj⟩ := h.exists_cell_presentation hoct
  have hplane : ∀ z : S, Surface.IsPlanarAt z := fun z => by
    obtain ⟨e, he⟩ := NormalSurfaces.exists_planeChart_of_hasPieceCoordinates h z
    exact ⟨e.symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      he, mem_univ _⟩
  obtain ⟨i, -⟩ := P.cover (Classical.arbitrary S)
  have : Nonempty (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) := ⟨i⟩
  have hP := P.isConnected_of_isPreconnected_compl_vertexSet
    (Surface.isPreconnected_compl_of_finite hplane P.finite_vertexSet)
  refine ⟨⟨(i.1, i.2.1), i.2.2.pos⟩, fun p q hp hq => ?_⟩
  exact (hP.2 ⟨p.1, p.2.1, ⟨p.2.2, hp⟩⟩ ⟨q.1, q.2.1, ⟨q.2.2, hq⟩⟩).lift
    (fun i => (i.1, i.2.1, (i.2.2 : ℕ))) fun a b hab => (hadj a b).1 hab

/-- **A surface is a sphere** exactly when it is connected with Euler characteristic two. -/
theorem nonempty_homeomorph_sphere_iff (h : g.HasPieceCoordinates S x)
    (hrev : g.HasNoReversedEdge) (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      IsConnected S ∧ eulerCharacteristic g x = 2 := by
  rw [h.nonempty_homeomorph_sphere_iff hrev hoct, Links.PieceCounts.hasEulerCharacteristic_iff hrev
    (g.arcSum_eq_of_hasPieceCoordinates h)]
  exact and_congr ⟨fun hc => NormalSurfaces.isConnected_of_hasPieceCoordinates h hc hoct,
    isConnectedCoordinates h hoct⟩ (by norm_num)

/-- Octagonal coordinates have one type of squares or octagons in each tetrahedron. -/
theorem isCompatible (hx : IsOctagonal x) : IsCompatible x := fun t k l hk hl hkl => by
  by_contra! h
  exact hkl (hx.2 t k l hk hl h.1 h.2)

/-- **Octagonal solutions** of the matching equations are the coordinates of surfaces with one
octagon. -/
theorem exists_surface [DecidableEq τ] (h : matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0)
    (hx : IsOctagonal x) : ∃ S, g.HasPieceCoordinates S x ∧ g.IsOctagonalAlmostNormalSurface S := by
  obtain ⟨S, hS⟩ := g.exists_hasPieceCoordinates_of_solves (solves_iff_arcSum.1 h) (isCompatible hx)
    (octagons_le_one hx)
  exact ⟨S, hS, (isOctagonal_iff hS).1 hx⟩

/-- **A surface with one octagon is fundamental**, that is, not a Haken sum, exactly when its
coordinates belong to the minimal Hilbert basis of the matching equations. -/
theorem forall_ne_add_iff [DecidableEq τ] (h : g.HasPieceCoordinates S x) (hx : IsOctagonal x) :
    (∀ (F G : Set g.space) (y z : τ × Fin 10 → ℕ), g.IsOctagonalAlmostNormalSurface F →
      g.IsNormalSurface G → G.Nonempty → g.HasPieceCoordinates F y → g.HasPieceCoordinates G z →
        x ≠ y + z) ↔ IsHilbertBasisElement (matchingEquations g) x := by
  have hsolves : ∀ {S : Set g.space} {x : τ × Fin 10 → ℕ}, g.HasPieceCoordinates S x →
      matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0 := fun h =>
    solves_iff_arcSum.2 (g.arcSum_eq_of_hasPieceCoordinates h)
  have h0 : ¬ IsOctagonal (0 : τ × Fin 10 → ℕ) := fun h => by simpa using h.1
  constructor
  · intro hfund
    have key : ∀ y z, matchingEquations g *ᵥ (fun k => (y k : ℤ)) = 0 →
        matchingEquations g *ᵥ (fun k => (z k : ℤ)) = 0 → x = y + z →
          (∑ t, ∑ k with 7 ≤ k, z (t, k)) = 0 → z = 0 := by
      intro y z hy hz hyz hzo
      by_contra hne
      have hyx : y ≤ x := hyz ▸ le_self_add
      have hzx : z ≤ x := hyz ▸ le_add_self
      have hyo : IsOctagonal y := by
        refine ⟨?_, fun t k l hk hl hyk hyl => hx.2 t k l hk hl (fun e => hyk ?_) fun e => hyl ?_⟩
        · have := hx.1
          simp only [hyz, Pi.add_apply, Finset.sum_add_distrib, hzo, add_zero] at this
          exact this
        · exact Nat.le_zero.1 (e ▸ hyx (t, k))
        · exact Nat.le_zero.1 (e ▸ hyx (t, l))
      have hzo' : ∀ t k, 7 ≤ k → z (t, k) = 0 := fun t k hk =>
        Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 hzo t (Finset.mem_univ t)) k (by simpa)
      obtain ⟨F, hF, hF'⟩ := exists_surface hy hyo
      obtain ⟨G, hG⟩ := g.exists_hasPieceCoordinates_of_solves (solves_iff_arcSum.1 hz)
        ((isCompatible hx).mono hzx) fun t =>
          (Finset.sum_eq_zero fun o _ => hzo' t _ (by simp [Fin.le_def])).le.trans zero_le_one
      obtain ⟨⟨t, k⟩, hk⟩ := Function.ne_iff.1 hne
      obtain ⟨D, hD, -, hU⟩ := hG t
      obtain ⟨w, hw⟩ := (isPieceOfType_topology (hD ⟨k, ⟨0, Nat.pos_of_ne_zero hk⟩⟩)).1
      exact hfund F G y z hF' (isNormalSurface hG hzo')
        ⟨_, hU.superset (mem_iUnion_of_mem _ hw)⟩ hF hG hyz
    refine ⟨hsolves h, fun e => h0 (e ▸ hx), fun y z hy hz hyz => ?_⟩
    have hsum := hx.1
    simp only [hyz, Pi.add_apply, Finset.sum_add_distrib] at hsum
    rcases (by omega : (∑ t, ∑ k with 7 ≤ k, y (t, k)) = 0 ∨ (∑ t, ∑ k with 7 ≤ k, z (t, k)) = 0)
      with e | e
    · exact .inl (key z y hz hy (hyz.trans (add_comm y z)) e)
    · exact .inr (key y z hy hz hyz e)
  · rintro ⟨-, -, hmin⟩ F G y z hF - ⟨w, hw⟩ hy hz hyz
    rcases hmin y z (hsolves hy) (hsolves hz) hyz with rfl | rfl
    · exact h0 ((isOctagonal_iff hy).2 hF)
    · obtain ⟨⟨t, w⟩, rfl⟩ := Quot.exists_rep w
      obtain ⟨D, -, -, hU⟩ := hz t
      obtain ⟨p, -⟩ := mem_iUnion.1 (hU.subset hw)
      exact p.2.elim0

/-- **Fundamental solutions** with one octagon and Euler characteristic two are realised by
spheres. -/
theorem exists_sphere [DecidableEq τ] (hrev : g.HasNoReversedEdge)
    (hx : IsHilbertBasisElement (matchingEquations g) x) (ho : IsOctagonal x)
    (hχ : eulerCharacteristic g x = 2) : ∃ S : Set g.space, g.HasPieceCoordinates S x ∧
      g.IsOctagonalAlmostNormalSurface S ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hsol := solves_iff_arcSum.1 hx.1
  have hcon : g.IsConnectedCoordinates x := by
    by_contra hcon
    obtain ⟨y, z, hyz, hy0, hz0, hy, hz⟩ :=
      g.exists_add_of_not_connected (isCompatible ho) hsol hx.2.1 hcon
    exact (hx.2.2 y z (solves_iff_arcSum.2 hy) (solves_iff_arcSum.2 hz) hyz).elim hy0 hz0
  obtain ⟨S, hS, hS'⟩ := exists_surface hx.1 ho
  refine ⟨S, hS, hS', (hS.nonempty_homeomorph_sphere_iff hrev (octagons_le_one ho)).2 ⟨hcon, ?_⟩⟩
  rw [Links.PieceCounts.hasEulerCharacteristic_iff hrev hsol, hχ]
  norm_num

/-- A single piece that solves the matching equations is a fundamental solution. -/
theorem isHilbertBasisElement_single {m n : Type*} [Fintype n] [DecidableEq n] {A : Matrix m n ℤ}
    {i : n} (h : A *ᵥ (fun k => ((Pi.single i 1 : n → ℕ) k : ℤ)) = 0) :
    IsHilbertBasisElement A (Pi.single i 1) := by
  refine ⟨h, fun h => by simpa using congrFun h i, fun v w _ _ hvw => ?_⟩
  have hi := congrFun hvw i
  have hj : ∀ j ≠ i, v j = 0 ∧ w j = 0 := fun j hj => by
    have := congrFun hvw j
    rw [Pi.single_eq_of_ne hj, Pi.add_apply] at this
    omega
  rw [Pi.single_eq_same, Pi.add_apply] at hi
  rcases (by omega : v i = 0 ∨ w i = 0) with h' | h'
  · exact .inl (funext fun j => if e : j = i then e ▸ h' else (hj j e).1)
  · exact .inr (funext fun j => if e : j = i then e ▸ h' else (hj j e).2)

end Published3.FundamentalSphere
