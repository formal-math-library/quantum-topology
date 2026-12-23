/-
Geometric finiteness of a combination along a tree from that of its edges and vertices.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.Combination
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspContinues
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspStabiliser

/-!
# Geometric finiteness of a combination along a tree

In a combination along a tree let the stabiliser of each edge be geometrically finite on the
frontier of its set and let the parabolic fixed points on the frontiers be bounded parabolic on
the sets left over at the vertices.  Then the cusps of the edges have full rank in the combined
group: each goes on to a neighbouring edge, and there are finitely many up to the group.  So every
point of the sphere is radial or bounded parabolic on the whole sphere for the combined group.

## Main results

* `Kleinian.isBoundedParabolicPoint_univ_of_edges`: the cusps of the edges have full rank.
* `Kleinian.radial_or_boundedParabolic_of_isTreePairing`: the combination theorem.
* `Kleinian.radial_or_boundedParabolic_of_vertices`: the theorem from the vertices.
-/

open Filter Topology Matrix Complex KleinMaskitCombination
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {V W G : Type*} [Group W] [MulAction W V] [Group G] [MulAction G (OnePoint ℂ)]
  {T : SimpleGraph V} {ρ : W →* G} {D : V → V → Set (OnePoint ℂ)} {Γ : Subgroup SL(2, ℂ)}
  {E : Set (V × V)} {H : V × V → Subgroup SL(2, ℂ)} {X : V × V → Set (OnePoint ℂ)}

/-- An element carrying a set to itself carries its frontier to itself. -/
theorem image_frontier_eq {γ : SL(2, ℂ)} {A B : Set (OnePoint ℂ)}
    (h : moebiusAtInfinity γ '' A = B) :
    moebiusAtInfinity γ '' frontier A = frontier B :=
  ((Deformation.moebiusHomeomorph γ).image_frontier A).trans (congrArg frontier h)

/-- A point on the frontier of the set of an edge fixed by a parabolic element that preserves the
set is a translate of a cusp of a representative edge. -/
theorem exists_cusp_of_parabolic [DiscreteTopology Γ]
    (hedge : ∀ x y, T.Adj x y → ∃ e ∈ E, ∃ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D x y)
    (hle : ∀ e ∈ E, H e ≤ Γ)
    (hinv : ∀ e ∈ E, ∀ h ∈ H e, moebiusAtInfinity h '' D e.1 e.2 = D e.1 e.2)
    (hstab : ∀ e ∈ E, ∀ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D e.1 e.2 → γ ∈ H e)
    (hGF : ∀ e ∈ E, IsGeometricallyFiniteOn (H e) (frontier (D e.1 e.2)) (X e))
    {v w : V} (hvw : T.Adj v w) {x : OnePoint ℂ} (hxf : x ∈ frontier (D v w)) {τ : SL(2, ℂ)}
    (hτ : τ ∈ Γ) (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ x = x) (hτD : moebiusAtInfinity τ '' D v w = D v w) :
    ∃ e ∈ E, ∃ x' ∈ X e, ∃ γ ∈ Γ,
      moebiusAtInfinity γ '' D e.1 e.2 = D v w ∧ moebiusAtInfinity γ x' = x := by
  obtain ⟨e', he', γ', hγ', hγ'D⟩ := hedge v w hvw
  set y := moebiusAtInfinity γ'⁻¹ x with hy
  have hyf : y ∈ frontier (D e'.1 e'.2) := by
    rw [← image_frontier_eq hγ'D] at hxf
    obtain ⟨a, ha, e⟩ := hxf
    rwa [hy, ← e, moebiusAtInfinity_inv_apply]
  have hσ' : γ'⁻¹ * τ * γ' ∈ H e' := hstab e' he' _
    (mul_mem (mul_mem (inv_mem hγ') hτ) hγ') (by
      rw [moebiusAtInfinity_mul_image, hγ'D, moebiusAtInfinity_mul_image, hτD, ← hγ'D,
        ← moebiusAtInfinity_mul_image, inv_mul_cancel, Set.image_congr fun a _ =>
          moebiusAtInfinity_one a, Set.image_id'])
  have : DiscreteTopology (H e') := DiscreteTopology.of_subset ‹DiscreteTopology Γ› (hle e' he')
  rcases (hGF e' he').radial_or_cusp y hyf with hrad | ⟨x', hx', h, hh, hhx⟩
  · refine absurd hrad (not_isRadialPoint_of_isParabolic hσ'
      ((isParabolic_conj_iff' γ' τ).2 hpar) ?_)
    rw [hy, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_apply_inv, hfix]
  · refine ⟨e', he', x', hx', γ' * h, mul_mem hγ' (hle e' he' hh), ?_, ?_⟩
    · rw [moebiusAtInfinity_mul_image, hinv e' he' h hh, hγ'D]
    · rw [moebiusAtInfinity_mul, hhx, hy, moebiusAtInfinity_apply_inv]

/-- **The cusps of the edges have full rank**: if parabolic fixed points on the frontiers of the
sets of edges are bounded parabolic on the sets left over at the vertices, the cusps of the
stabilisers of the edges are bounded parabolic on the whole sphere for the combined group. -/
theorem isBoundedParabolicPoint_univ_of_edges [DiscreteTopology Γ] (hP : IsTreePairing T ρ D)
    (hconn : ∀ {a b}, T.Adj a b → IsConnected (D a b))
    (hfr : ∀ {a b}, T.Adj a b → frontier (D a b) = frontier (D b a))
    (hperm : ∀ u v, T.Adj u v → ∀ γ ∈ Γ, moebiusAtInfinity γ '' D u v = D u v →
      ∀ w, T.Adj v w → ∃ w', T.Adj v w' ∧ moebiusAtInfinity γ '' D v w = D v w')
    (hlocal : ∀ u v, T.Adj u v → ∀ x ∈ frontier (D u v), ∀ τ ∈ Γ,
      (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity τ x = x →
      moebiusAtInfinity τ '' D u v = D u v →
      IsBoundedParabolicPoint Γ {a | ∀ y, T.Adj v y → a ∉ D v y} x)
    (hE : E.Finite) (hadj : ∀ e ∈ E, T.Adj e.1 e.2)
    (hedge : ∀ x y, T.Adj x y → ∃ e ∈ E, ∃ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D x y)
    (hle : ∀ e ∈ E, H e ≤ Γ)
    (hinv : ∀ e ∈ E, ∀ h ∈ H e, moebiusAtInfinity h '' D e.1 e.2 = D e.1 e.2)
    (hstab : ∀ e ∈ E, ∀ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D e.1 e.2 → γ ∈ H e)
    (hX : ∀ e ∈ E, X e ⊆ frontier (D e.1 e.2))
    (hGF : ∀ e ∈ E, IsGeometricallyFiniteOn (H e) (frontier (D e.1 e.2)) (X e)) :
    ∀ e ∈ E, ∀ x ∈ X e, IsBoundedParabolicPoint Γ Set.univ x := by
  refine isBoundedParabolicPoint_univ_of_isTreePairing hP hE hadj hle hinv
    (fun e he => (hGF e he).finite)
    (fun e he x hx => ((hGF e he).isBoundedParabolicPoint x hx).1) ?_
  intro u v huv e he x hx γ hγ hγD
  obtain ⟨σ, hσ, hσpar, hσfix⟩ := ((hGF e he).isBoundedParabolicPoint x hx).1
  set τ := γ * σ * γ⁻¹ with hτdef
  have hτ : τ ∈ Γ := mul_mem (mul_mem hγ (hle e he hσ)) (inv_mem hγ)
  have hτpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
    have := (isParabolic_conj_iff' γ⁻¹ σ).2 hσpar
    rwa [inv_inv] at this
  have hτfix : moebiusAtInfinity τ (moebiusAtInfinity γ x) = moebiusAtInfinity γ x := by
    rw [hτdef, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hσfix]
  have hτD : moebiusAtInfinity τ '' D u v = D u v := by
    rw [← hγD, ← moebiusAtInfinity_mul_image, hτdef, inv_mul_cancel_right,
      moebiusAtInfinity_mul_image, hinv e he σ hσ]
  have hfrx : moebiusAtInfinity γ x ∈ frontier (D u v) :=
    image_frontier_eq hγD ▸ ⟨x, hX e he hx, rfl⟩
  refine (exists_adj_of_isBoundedParabolicPoint hP hconn huv (hfr huv ▸ hfrx) hτ hτpar hτfix hτD
    (hperm u v huv τ hτ hτD) (hlocal u v huv _ hfrx τ hτ hτpar hτfix hτD)).imp_right ?_
  rintro ⟨w, hw, hne, hwf, hwτ⟩
  refine ⟨w, hw, hne, ?_⟩
  -- the parabolic point is a cusp of the stabiliser of the next edge
  exact exists_cusp_of_parabolic hedge hle hinv hstab hGF hw hwf hτ hτpar hτfix hwτ

/-- **Combination along a tree preserves geometric finiteness.**  Let the stabiliser in the
discrete group `Γ` of the set of each of finitely many representative edges be geometrically
finite on its frontier, each frontier belonging to finitely many edges.  If every point left over
at a vertex is radial or bounded parabolic on the whole sphere, and every parabolic fixed point on
a frontier is bounded parabolic on the set left over at the vertex, then every point of the
sphere is radial or bounded parabolic on the whole sphere. -/
theorem radial_or_boundedParabolic_of_isTreePairing [DiscreteTopology Γ]
    (hP : IsTreePairing T ρ D) (hconn : ∀ {a b}, T.Adj a b → IsConnected (D a b))
    (hfr : ∀ {a b}, T.Adj a b → frontier (D a b) = frontier (D b a))
    (hperm : ∀ u v, T.Adj u v → ∀ γ ∈ Γ, moebiusAtInfinity γ '' D u v = D u v →
      ∀ w, T.Adj v w → ∃ w', T.Adj v w' ∧ moebiusAtInfinity γ '' D v w = D v w')
    (hlocal : ∀ u v, T.Adj u v → ∀ x ∈ frontier (D u v), ∀ τ ∈ Γ,
      (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity τ x = x →
      moebiusAtInfinity τ '' D u v = D u v →
      IsBoundedParabolicPoint Γ {a | ∀ y, T.Adj v y → a ∉ D v y} x)
    (hcore : ∀ v a, (∀ y, T.Adj v y → a ∉ D v y) → IsRadialPoint Γ a ∨
      IsBoundedParabolicPoint Γ Set.univ a)
    (hE : E.Finite) (hadj : ∀ e ∈ E, T.Adj e.1 e.2)
    (hedge : ∀ x y, T.Adj x y → ∃ e ∈ E, ∃ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D x y)
    (hmult : ∀ J, {e : V × V | T.Adj e.1 e.2 ∧ frontier (D e.1 e.2) = J}.Finite)
    (hle : ∀ e ∈ E, H e ≤ Γ)
    (hinv : ∀ e ∈ E, ∀ h ∈ H e, moebiusAtInfinity h '' D e.1 e.2 = D e.1 e.2)
    (hstab : ∀ e ∈ E, ∀ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D e.1 e.2 → γ ∈ H e)
    (hGF : ∀ e ∈ E, IsGeometricallyFiniteOn (H e) (frontier (D e.1 e.2)) (X e))
    (a : OnePoint ℂ) : IsRadialPoint Γ a ∨ IsBoundedParabolicPoint Γ Set.univ a := by
  have hinvF : ∀ e ∈ E, ∀ h ∈ H e, ∀ x ∈ frontier (D e.1 e.2),
      moebiusAtInfinity h x ∈ frontier (D e.1 e.2) := fun e he h hh x hx =>
    image_frontier_eq (hinv e he h hh) ▸ ⟨x, hx, rfl⟩
  -- only the cusps on the frontier matter
  have hGF' : ∀ e ∈ E, IsGeometricallyFiniteOn (H e) (frontier (D e.1 e.2))
      (X e ∩ frontier (D e.1 e.2)) := fun e he => (hGF e he).inter (hinvF e he)
  refine radial_or_boundedParabolic_of_geometricallyFinite_edges hP hcore hE
    (fun x y hxy => ?_) hmult hle hinvF hGF'
    (isBoundedParabolicPoint_univ_of_edges hP hconn hfr hperm hlocal hE hadj hedge hle hinv hstab
      (fun _ _ => Set.inter_subset_right) hGF') a
  obtain ⟨e, he, γ, hγ, hD⟩ := hedge x y hxy
  exact ⟨e, he, γ, hγ, (image_frontier_eq hD).symm⟩

/-- **Combination along a tree preserves geometric finiteness, from the vertices.**  Let every
point left over at a vertex be radial or bounded parabolic on that set for the subgroup `Hv` of the
vertex, which holds the elements preserving the sets of the edges there and permutes these sets.
Then every point of the sphere is radial or bounded parabolic on the whole sphere: such a
parabolic point has full rank or is a cusp of an edge. -/
theorem radial_or_boundedParabolic_of_vertices [DiscreteTopology Γ]
    (hP : IsTreePairing T ρ D) (hconn : ∀ {a b}, T.Adj a b → IsConnected (D a b))
    (hfr : ∀ {a b}, T.Adj a b → frontier (D a b) = frontier (D b a))
    {Hv : V → Subgroup SL(2, ℂ)} (hvle : ∀ v, Hv v ≤ Γ)
    (hvperm : ∀ v, ∀ γ ∈ Hv v, ∀ w, T.Adj v w →
      ∃ w', T.Adj v w' ∧ moebiusAtInfinity γ '' D v w = D v w')
    (hvmem : ∀ u v, T.Adj u v → ∀ γ ∈ Γ, moebiusAtInfinity γ '' D u v = D u v → γ ∈ Hv v)
    (hvertex : ∀ v a, (∀ y, T.Adj v y → a ∉ D v y) → IsRadialPoint (Hv v) a ∨
      IsBoundedParabolicPoint (Hv v) {b | ∀ y, T.Adj v y → b ∉ D v y} a)
    (hE : E.Finite) (hadj : ∀ e ∈ E, T.Adj e.1 e.2)
    (hedge : ∀ x y, T.Adj x y → ∃ e ∈ E, ∃ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D x y)
    (hmult : ∀ J, {e : V × V | T.Adj e.1 e.2 ∧ frontier (D e.1 e.2) = J}.Finite)
    (hle : ∀ e ∈ E, H e ≤ Γ)
    (hinv : ∀ e ∈ E, ∀ h ∈ H e, moebiusAtInfinity h '' D e.1 e.2 = D e.1 e.2)
    (hstab : ∀ e ∈ E, ∀ γ ∈ Γ, moebiusAtInfinity γ '' D e.1 e.2 = D e.1 e.2 → γ ∈ H e)
    (hGF : ∀ e ∈ E, IsGeometricallyFiniteOn (H e) (frontier (D e.1 e.2)) (X e))
    (a : OnePoint ℂ) : IsRadialPoint Γ a ∨ IsBoundedParabolicPoint Γ Set.univ a := by
  have hperm : ∀ u v, T.Adj u v → ∀ γ ∈ Γ, moebiusAtInfinity γ '' D u v = D u v →
      ∀ w, T.Adj v w → ∃ w', T.Adj v w' ∧ moebiusAtInfinity γ '' D v w = D v w' :=
    fun u v huv γ hγ hD => hvperm v γ (hvmem u v huv γ hγ hD)
  -- parabolic fixed points on the frontiers are not radial at the vertex
  have hlocal : ∀ u v, T.Adj u v → ∀ x ∈ frontier (D u v), ∀ τ ∈ Γ,
      (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity τ x = x →
      moebiusAtInfinity τ '' D u v = D u v →
      IsBoundedParabolicPoint Γ {a | ∀ y, T.Adj v y → a ∉ D v y} x := by
    intro u v huv x hx τ hτ hpar hfix hD
    have : DiscreteTopology (Hv v) := DiscreteTopology.of_subset ‹DiscreteTopology Γ› (hvle v)
    refine ((hvertex v x fun y hy hmem => ?_).resolve_left
      (not_isRadialPoint_of_isParabolic (hvmem u v huv τ hτ hD) hpar hfix)).mono (hvle v)
    rw [hfr huv] at hx
    obtain ⟨z, hz, hzu⟩ := mem_closure_iff.1 hx.1 _ (hP.isOpen hy) hmem
    rcases eq_or_ne y u with rfl | hne
    · exact hx.2 ((hP.isOpen hy).interior_eq.symm ▸ hmem)
    · exact (hP.disjoint_of_ne hy huv.symm hne).notMem_of_mem_left hz hzu
  have hinvF : ∀ e ∈ E, ∀ h ∈ H e, ∀ x ∈ frontier (D e.1 e.2),
      moebiusAtInfinity h x ∈ frontier (D e.1 e.2) := fun e he h hh x hx =>
    image_frontier_eq (hinv e he h hh) ▸ ⟨x, hx, rfl⟩
  have hGF' : ∀ e ∈ E, IsGeometricallyFiniteOn (H e) (frontier (D e.1 e.2))
      (X e ∩ frontier (D e.1 e.2)) := fun e he => (hGF e he).inter (hinvF e he)
  have hcusp := isBoundedParabolicPoint_univ_of_edges hP hconn hfr hperm hlocal hE hadj hedge hle
    hinv hstab (fun _ _ => Set.inter_subset_right) hGF'
  refine radial_or_boundedParabolic_of_isTreePairing hP hconn hfr hperm hlocal (fun v a ha => ?_)
    hE hadj hedge hmult hle hinv hstab hGF a
  rcases hvertex v a ha with hr | hb
  · exact Or.inl (hr.mono (hvle v))
  obtain ⟨τ, hτv, hpar, hfix⟩ := hb.1
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq a
  change moebiusAtInfinity g OnePoint.infty = a at hg
  subst hg
  refine Or.inr (((hb.mono (hvle v)).univ_or_strip (hvle v hτv) hpar hfix).elim id
    fun ⟨M, hM⟩ => ?_)
  obtain ⟨w, hw, -, hwf, hwτ⟩ := exists_adj_halfPlane_of_strip hP hpar hfix ha (hvperm v τ hτv) hM
    (ε := Complex.I) (by simp)
  obtain ⟨e, he, x', hx', γ, hγ, -, hγx⟩ := exists_cusp_of_parabolic hedge hle hinv hstab hGF' hw
    hwf (hvle v hτv) hpar hfix hwτ
  exact hγx ▸ (hcusp e he x' hx').translate hγ

end Kleinian
