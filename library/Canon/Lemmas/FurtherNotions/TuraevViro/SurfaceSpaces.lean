/-
The dimensions of the spaces of surfaces in the Turaev–Viro theory of graded vector spaces.
-/
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FiniteGauge.HolonomyExists
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.FundamentalGroup.FlatTorusHolonomy
import Canon.Lemmas.Links3.HQFT.CylinderTriangulation
import Canon.Lemmas.FurtherNotions.TuraevViro.FlatColourings

/-!
# Spaces of surfaces of every genus

For the vector spaces graded by a finite group the Turaev–Viro theory gives a connected surface a
space whose dimension is the number of the homomorphisms from its fundamental group to the group,
up to conjugation.  For the torus these are the pairs of commuting elements up to conjugation, as
many as there are simple objects in the centre of the category: `n²` for a commutative group of
order `n`, and `8` for the symmetric group on three letters.

## Main results

* `FurtherNotions.TuraevViro.finrank_space_eq_card_gaugeClasses`: flat colourings up to gauge.
* `FurtherNotions.TuraevViro.finrank_space_eq_card_orbits`: homomorphisms up to conjugation.
* `FurtherNotions.TuraevViro.card_mul_finrank_space_torus`: the torus.
* `FurtherNotions.TuraevViro.finrank_space_torus_of_commGroup`,
  `FurtherNotions.TuraevViro.finrank_space_torus_perm_three`: two examples.
-/

open DefectTQFT HQFT
open scoped Manifold

universe w v'

noncomputable section

namespace FurtherNotions.TuraevViro

variable {k : Type w} [Field k] [CharZero k] {G : Type} [Group G] [Finite G] {n : ℕ}
  (f : Fin n ≃ G)

section Space

variable {X : Type v'} [TopologicalSpace X] {x : X} {H : HQFT.{0} X x 2 k}

/-- **The space of a surface** has as its dimension the number of the gauge classes of colourings
of any triangulation of class `C¹`. -/
theorem finrank_space_eq_card_gaugeClasses (h : IsTuraevViroTheory (Lines.family k f) H)
    (M : XManifold.{0} X x 2) (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1) :
    Module.finrank k (H.space M) =
      Nat.card (Quotient (gaugeClasses k f T.complex.toPreAbstractSimplicialComplex)) := by
  obtain ⟨hC, hd, hS, emb, hinj, hrange, -⟩ := h
  obtain ⟨F, hF⟩ := Published3.exists_cylinderTriangulation M T hT
  let W := M.cylinderCobordism
  let Cy := M.cylinderData
  have hsum : F.stateSum (Lines.family k f) = relativeStateSum k (Lines.family k f) Finset.univ
      F.T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
      (F.T.signedOrderings fun s => -F.sign s)
      T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) F.ι₀
      T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) F.ι₁ :=
    (FurtherTheory.stateSum_eq_fusionStateSum ..).trans <| funext fun _ => funext fun _ => if_pos
      (FurtherTheory.isGradedColours_of_existsUnique Unit hC.1 hS)
  rw [← LinearMap.finrank_range_of_inj (hinj M T hT), hrange M T hT W Cy F hF]
  refine (congrArg Matrix.rank hsum).trans ?_
  let j₀ : C(M.M, W.W) := ⟨fun m => W.incl₀ (Cy.base₀.toDiffeomorph m),
    W.isClosedEmbedding₀.continuous.comp Cy.base₀.toDiffeomorph.continuous⟩
  let j₁ : C(M.M, W.W) := ⟨fun m => W.incl₁ (Cy.base₁.toDiffeomorph m),
    W.isClosedEmbedding₁.continuous.comp Cy.base₁.toDiffeomorph.continuous⟩
  let r : C(W.W, M.M) := ⟨fun z => (Cy.toDiffeomorph.symm z).1,
    continuous_fst.comp Cy.toDiffeomorph.symm.continuous⟩
  let K : j₀.Homotopy j₁ :=
    { toFun := fun q => Cy.toDiffeomorph (q.2, q.1)
      continuous_toFun := Cy.toDiffeomorph.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun m => Cy.zero m
      map_one_left := fun m => Cy.one m }
  have hrange₀ : Set.range j₀ = Set.range W.incl₀ :=
    Cy.base₀.toDiffeomorph.surjective.range_comp W.incl₀
  have hrange₁ : Set.range j₁ = Set.range W.incl₁ :=
    Cy.base₁.toDiffeomorph.surjective.range_comp W.incl₁
  refine rank_relativeStateSum_cylinder f (j₀ := j₀) (j₁ := j₁) ((colourDim_univ _).trans_ne hd)
    F.isFundamentalCycle (by rw [hrange₀, hrange₁]; exact W.range_union.symm.subset)
    (by rw [hrange₀, hrange₁]; exact W.disjoint_range)
    ⟨F.isSubtriangulation₀.injective, F.isSubtriangulation₀.lt, F.isSubtriangulation₀.mem,
      F.isSubtriangulation₀.apply⟩
    ⟨F.isSubtriangulation₁.injective, F.isSubtriangulation₁.lt, F.isSubtriangulation₁.mem,
      F.isSubtriangulation₁.apply⟩ (r := r) (ContinuousMap.ext fun m => ?_) K
  exact congrArg Prod.fst ((congrArg Cy.toDiffeomorph.symm (Cy.zero m).symm).trans
    (Cy.toDiffeomorph.symm_apply_apply _))

end Space

section Orbits

variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] (T : TriangulationB Y) (y : Y)

omit [CharZero k] in
/-- The colourings by two flat bundles are gauge equivalent exactly if the holonomies at a point
are conjugate. -/
theorem gaugeClasses_transportColouring_iff (ρ ρ' : PathTransport Y G) :
    gaugeClasses k f T.complex.toPreAbstractSimplicialComplex (transportColouring T k f ρ)
      (transportColouring T k f ρ') ↔
      ∃ g : G, ∀ c, ρ'.holonomyHom y c = g * ρ.holonomyHom y c * g⁻¹ := by
  constructor
  · rintro ⟨g, hg⟩
    have hv : Function.Injective fun v => T.toHomeomorph (T.complex.vertex v) :=
      T.toHomeomorph.injective.comp T.complex.vertex_injective
    let a : Y → G := Function.extend (fun v => T.toHomeomorph (T.complex.vertex v))
      (fun v => (g v)⁻¹) fun _ => 1
    have ha : ∀ v, a (T.toHomeomorph (T.complex.vertex v)) = (g v)⁻¹ := fun v =>
      hv.extend_apply _ _ v
    have h : transportColouring T k f (ρ.gauge a) = transportColouring T k f ρ' := by
      rw [transportColouring_gauge, ← hg]
      simp only [ha, inv_inv]
    obtain ⟨b, -, hb⟩ := FurtherTheory.exists_eq_gauge_of_edgeValue_eq T (ρ.gauge a) ρ' fun e => by
      have he := deg_transportColouring (k := k) f (ρ.gauge a) (T.ordEdgeEquiv.symm e)
      rw [h, deg_transportColouring, Equiv.apply_symm_apply] at he
      exact (inv_injective he).symm
    refine ⟨(a y * b y)⁻¹, fun c => ?_⟩
    rw [hb, PathTransport.gauge_gauge, PathTransport.holonomyHom_gauge, inv_inv]
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := FiniteGauge.exists_eq_gauge_of_holonomyHom_eq (ρ.gauge fun _ => g⁻¹) ρ' y
      (MonoidHom.ext fun c => by rw [hg, PathTransport.holonomyHom_gauge, inv_inv])
    rw [ha, PathTransport.gauge_gauge, transportColouring_gauge]
    exact ⟨_, rfl⟩

omit [CharZero k] in
/-- On a connected space the gauge classes of colourings are the homomorphisms from the
fundamental group up to conjugation. -/
theorem card_gaugeClasses_eq_card_orbits :
    Nat.card (Quotient (gaugeClasses k f T.complex.toPreAbstractSimplicialComplex)) =
      (letI := MonoidHom.conjMulAction (FundamentalGroup Y y) G
       Nat.card (MulAction.orbitRel.Quotient G (FundamentalGroup Y y →* G))) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup Y y) G
  let φ : PathTransport Y G →
      Quotient (gaugeClasses k f T.complex.toPreAbstractSimplicialComplex) :=
    fun ρ => Quotient.mk _ (transportColouring T k f ρ)
  let ψ : PathTransport Y G → MulAction.orbitRel.Quotient G (FundamentalGroup Y y →* G) :=
    fun ρ => Quotient.mk _ (ρ.holonomyHom y)
  have hφ : Function.Surjective φ := fun q => by
    induction q using Quotient.inductionOn with
    | _ c =>
      obtain ⟨ρ, rfl⟩ := exists_transportColouring_eq f c
      exact ⟨ρ, rfl⟩
  have hψ : Function.Surjective ψ := fun q => by
    induction q using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨ρ, rfl⟩ := PathTransport.exists_holonomyHom_eq y γ
      exact ⟨ρ, rfl⟩
  have hker : Setoid.ker φ = Setoid.ker ψ := by
    ext ρ ρ'
    refine Quotient.eq.trans ((gaugeClasses_transportColouring_iff f T y _ _).trans ?_)
    exact (MonoidHom.mem_orbit_conjMulAction_iff _ _).symm.trans
      ((MulAction.orbitRel_apply.symm.trans Quotient.eq.symm).trans eq_comm)
  exact Nat.card_congr ((Setoid.quotientKerEquivOfSurjective φ hφ).symm.trans
    ((Quotient.congrRight fun a b => by rw [hker]).trans
      (Setoid.quotientKerEquivOfSurjective ψ hψ)))

end Orbits

section Surfaces

variable {X : Type v'} [TopologicalSpace X] {x : X} {H : HQFT.{0} X x 2 k}

/-- **The space of a connected surface** has as its dimension the number of the homomorphisms from
the fundamental group to the group, up to conjugation. -/
theorem finrank_space_eq_card_orbits (h : IsTuraevViroTheory (Lines.family k f) H)
    (M : XManifold.{0} X x 2) [PathConnectedSpace M.M] (m : M.M) :
    Module.finrank k (H.space M) =
      (letI := MonoidHom.conjMulAction (FundamentalGroup M.M m) G
       Nat.card (MulAction.orbitRel.Quotient G (FundamentalGroup M.M m →* G))) := by
  obtain ⟨T, hT⟩ := FurtherTheory.SmoothTriangulation.exists_isOfClass_one (𝓡 2) M.M
  rw [finrank_space_eq_card_gaugeClasses f h M T hT, card_gaugeClasses_eq_card_orbits f T m]

/-- **The space of the torus.**  Its dimension times the order of the group is the number of the
triples of commuting elements. -/
theorem card_mul_finrank_space_torus (h : IsTuraevViroTheory (Lines.family k f) H) :
    Nat.card G * Module.finrank k (H.space (SurfaceModel.torusX x)) =
      Nat.card {p : G × G × G // Commute p.1 p.2.1 ∧ Commute p.1 p.2.2 ∧ Commute p.2.1 p.2.2} := by
  have : PathConnectedSpace (SurfaceModel.torusX x).M := Manifold.FlatTorus.pathConnectedSpace 2
  let P := FundamentalGroup (Manifold.FlatTorus 2) 0
  let _ := MonoidHom.conjMulAction P G
  rw [finrank_space_eq_card_orbits f h (SurfaceModel.torusX x) (0 : Manifold.FlatTorus 2), mul_comm]
  refine (Nat.card_prod _ _).symm.trans ((Nat.card_congr
    (MulAction.sigmaFixedByEquivOrbitsProdGroup G (P →* G))).symm.trans ?_)
  have hfix : ∀ (g : G) (γ : P →* G), g • γ = γ ↔ Commute g (γ (Manifold.FlatTorus.coordClass 0)) ∧
      Commute g (γ (Manifold.FlatTorus.coordClass 1)) := by
    intro g γ
    have hc : ∀ c, (g • γ) c = γ c ↔ Commute g (γ c) := fun c => mul_inv_eq_iff_eq_mul
    exact ⟨fun e => ⟨(hc _).1 (DFunLike.congr_fun e _), (hc _).1 (DFunLike.congr_fun e _)⟩,
      fun e => Manifold.FlatTorus.monoidHom_ext_coordClass ((hc _).2 e.1) ((hc _).2 e.2)⟩
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨(q.1,
    q.2.1 (Manifold.FlatTorus.coordClass 0), q.2.1 (Manifold.FlatTorus.coordClass 1)),
    ((hfix _ _).1 q.2.2).1, ((hfix _ _).1 q.2.2).2,
      (Manifold.FlatTorus.eq_pairHom q.2.1).choose⟩) ⟨?_, ?_⟩)
  · rintro ⟨g, γ, hγ⟩ ⟨g', γ', hγ'⟩ e
    obtain ⟨rfl, e0, e1⟩ : g = g' ∧ _ ∧ _ := by simpa using e
    obtain rfl := Manifold.FlatTorus.monoidHom_ext_coordClass e0 e1
    rfl
  · rintro ⟨⟨g, a, b⟩, hga, hgb, hab⟩
    have h0 := Manifold.FlatTorus.pairHom_coordClass_zero a b hab
    have h1 := Manifold.FlatTorus.pairHom_coordClass_one a b hab
    exact ⟨⟨g, Manifold.FlatTorus.pairHom a b hab, (hfix _ _).2
      ⟨by rw [h0]; exact hga, by rw [h1]; exact hgb⟩⟩,
      Subtype.ext (Prod.ext rfl (Prod.ext h0 h1))⟩

/-- For a commutative group of order `n` the space of the torus has dimension `n²`. -/
theorem finrank_space_torus_of_commGroup {A : Type} [CommGroup A] [Finite A] (f : Fin n ≃ A)
    (h : IsTuraevViroTheory (Lines.family k f) H) :
    Module.finrank k (H.space (SurfaceModel.torusX x)) = n ^ 2 := by
  have hn : Nat.card A = n := by rw [← Nat.card_congr f, Nat.card_fin]
  have h' := card_mul_finrank_space_torus f h
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun p : A × A × A =>
    ⟨Commute.all _ _, Commute.all _ _, Commute.all _ _⟩), Nat.card_prod, Nat.card_prod, hn] at h'
  have hpos : 0 < n := hn ▸ Nat.card_pos
  rw [sq]
  exact Nat.eq_of_mul_eq_mul_left hpos h'

/-- For the symmetric group on three letters the space of the torus has dimension `8`. -/
theorem finrank_space_torus_perm_three (f : Fin n ≃ Equiv.Perm (Fin 3))
    (h : IsTuraevViroTheory (Lines.family k f) H) :
    Module.finrank k (H.space (SurfaceModel.torusX x)) = 8 := by
  have h' := card_mul_finrank_space_torus f h
  have hn : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have h48 : Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
      Commute p.1 p.2.1 ∧ Commute p.1 p.2.2 ∧ Commute p.2.1 p.2.2} = 48 := by
    change Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
      p.1 * p.2.1 = p.2.1 * p.1 ∧ p.1 * p.2.2 = p.2.2 * p.1 ∧ p.2.1 * p.2.2 = p.2.2 * p.2.1} = 48
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  rw [hn, h48] at h'
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h'

end Surfaces

end FurtherNotions.TuraevViro

end
