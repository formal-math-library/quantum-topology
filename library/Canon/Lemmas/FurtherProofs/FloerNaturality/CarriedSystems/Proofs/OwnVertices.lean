/-
The vertex of a transitive system that is read on the surface of a given diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.ReadVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingNecks

/-!
# The vertex on the surface of a diagram

A transitive system over a pointed diagram is carried to the system of an analytic diagram.  The
circles that are carried to those of the analytic diagram, with its surface, data and path, are a
vertex of the system.  It is the reading of the analytic diagram, and it is standard on every disc
over which the data of the analytic diagram are.

## Main definition

* `FurtherProofs.FloerNaturality.ownVertex`: the vertex.

## Main results

* `FurtherProofs.FloerNaturality.markedDiagram_imageCircles`: the marked diagram is the analytic
  one.
* `FurtherProofs.FloerNaturality.isReadVertex_ownVertex`: the vertex is the reading.
* `FurtherProofs.FloerNaturality.isGood_ownVertex`: the vertex is standard on the disc.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Stab
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Pointed diagrams with the same circles and basepoints on one surface are equal. -/
theorem PointedDiagram.eq_of_circles {D : PointedDiagram} {g k d : ℕ} (hk : D.k = k)
    (hd : D.d = d) {a b : Fin d → Circle → D.Surface} {w : Fin k → D.Surface}
    (ha : ∀ i, D.lower i = a (Fin.cast hd i)) (hb : ∀ i, D.upper i = b (Fin.cast hd i))
    (hw : ∀ i, D.w i = w (Fin.cast hk i)) {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂} :
    D = ⟨g, k, d, h₁, h₂, D.Surface, h₃, a, b, w, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := by
  subst hk hd
  obtain rfl : D.lower = a := funext ha
  obtain rfl : D.upper = b := funext hb
  obtain rfl : D.w = w := funext hw
  obtain rfl : D.genus = g := by have := D.d_add_one; omega
  rfl

section Cast

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {n n' : ℕ} (e : n' = n)

/-- The path for an equal number is the same. -/
theorem castPath_heq (K : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S n')) :
    HEq (castPath e K) K := by
  subst e
  rfl

/-- The change of the number is continuous. -/
theorem continuous_castPath : Continuous (castPath (S := S) e) := by
  subst e
  exact continuous_id

end Cast

/-- **Data on an equal diagram** are carried data. -/
theorem exists_markedData_heq {D D' : PointedDiagram} {Z : MarkedSurface D.Surface}
    (e : markedDiagram D Z = D') (A' : AnalyticData D') :
    ∃ A : AnalyticData D, HEq (markedData Z A).nearDiagonal A'.nearDiagonal ∧
      HEq (markedData Z A).metric A'.metric := by
  subst e
  exact ⟨pulledData Z A', heq_of_eq (nearDiagonal_pulledData Z A'),
    heq_of_eq (eq_metric_markedData (inner_metric_pulledData Z A')).symm⟩

/-- Data with the same open set and metric on equal diagrams have the same paths. -/
theorem AnalyticData.isPath_iff_of_heq {D D' : PointedDiagram} (e : D = D') {A : AnalyticData D}
    {A' : AnalyticData D'} (hV : HEq A.nearDiagonal A'.nearDiagonal) (hg : HEq A.metric A'.metric)
    {J : D.target.Path D.d} {J' : D'.target.Path D'.d} (hJ : HEq J J') :
    A.IsPath J ↔ A'.IsPath J' := by
  subst e
  obtain rfl := eq_of_heq hJ
  exact iff_of_eq (congrArg₂ (fun V g => IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (eq_of_heq hV) (eq_of_heq hg))

/-- Sets of tuples with a point in a set, for an equal number of points. -/
theorem forall_mem_of_heq {S : Type*} [TopologicalSpace S] {d d' : ℕ} (e : d = d')
    {V : Set (SymmetricProductSpace S d)} {V' : Set (SymmetricProductSpace S d')} (h : HEq V V')
    {U : Set S} (hV : ∀ x, (∃ a ∈ SymmetricProductSpace.points x, a ∈ U) → x ∈ V')
    (x : SymmetricProductSpace S d) (hx : ∃ a ∈ SymmetricProductSpace.points x, a ∈ U) : x ∈ V := by
  subst e
  obtain rfl := eq_of_heq h
  exact hV x hx

variable {X : BasedThreeManifold}

section Diagram

variable {n : AnalyticDiagram X.orientation} {hd : 0 < n.genus + 1 - 1} {E : PointedDiagram}
  {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.Surface} (hψ : IsOrientationPreservingOn ψ univ)
  (hk : E.k = 1) {m : Fin E.k} (hm : ψ (E.w m) = n.basepoint) (hE : E.d = n.genus + 1 - 1)
  {ha : IsDiagramFamily E (imageCircles (P := AnalyticBridge.pointed n hd) ψ.symm hE n.lower)}
  {hb : IsDiagramFamily E (imageCircles (P := AnalyticBridge.pointed n hd) ψ.symm hE n.upper)} {hx}

include hk hm in
/-- **The circles of a diagram on another surface** are those of the diagram. -/
theorem markedDiagram_imageCircles :
    markedDiagram (withCircles ha hb hx) ⟨n.Surface, ψ, hψ⟩ = AnalyticBridge.pointed n hd := by
  have hc : ∀ c : Circle → n.Surface, ψ ∘ ψ.symm ∘ c = c := fun c =>
    funext fun t => ψ.apply_symm_apply (c t)
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  exact PointedDiagram.eq_of_circles (D := markedDiagram (withCircles ha hb hx) ⟨n.Surface, ψ, hψ⟩)
    hk hE (fun i => hc _) (fun i => hc _) fun i => Subsingleton.elim m i ▸ hm

end Diagram

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {s : X.SpinClass} {n : FloerVertex X f s}
  {E : PointedDiagram} {m : Fin E.k} {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
  (hψ : IsOrientationPreservingOn ψ univ) (hk : E.k = 1) (hm : ψ (E.w m) = n.diagram.basepoint)
  (hE : E.d = n.diagram.genus + 1 - 1) {hd : 0 < n.diagram.genus + 1 - 1}
  {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ)
  (C : IsCarriedSystem (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (0 : Fin 1)
    (spinTuples s n.diagram) (fun {_} => IsGuardedSetting χ (0 : Fin 1) n.diagram.lower
      n.diagram.upper) n.diagram.lower n.diagram.upper m S Q a₀ b₀) (hQ : IsSidedClass m S Q)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hm in
/-- The images of the circles are such circles. -/
theorem isDiagramFamily_own : IsDiagramFamily E
      (imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.lower) ∧
    IsDiagramFamily E
      (imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.upper) := by
  have hm' : ψ.symm ((AnalyticBridge.pointed n.diagram hd).w (0 : Fin 1)) = E.w m :=
    ψ.toEquiv.symm_apply_eq.2 hm.symm
  exact ⟨isDiagramFamily_imageCircles (P := AnalyticBridge.pointed n.diagram hd) hE rfl hk hm'
      (FloerAnalysis.Isotopy.isDiagramFamily_lower _),
    isDiagramFamily_imageCircles (P := AnalyticBridge.pointed n.diagram hd) hE rfl hk hm'
      (FloerAnalysis.Isotopy.isDiagramFamily_upper _)⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hm hχ C in
/-- They are a setting of the system. -/
theorem setting_own (f' : Flavour) (hs : n.diagram.IsAdmissibleFor f' s) : Q f'
    ![imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.lower,
      imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.upper]
      {0} {1} := by
  have hF := isDiagramFamily_own (hd := hd) hk hm hE
  obtain ⟨-, ha, hb⟩ := isPair_of hd (D := n.diagram) rfl rfl rfl
  have key : ∀ {c c' : CircleFamily (AnalyticBridge.pointed n.diagram hd)},
      (range fun i => range (n.diagram.inclusion ∘ c' i)) =
        (range fun i => range (n.diagram.inclusion ∘ c i)) →
      (range fun i => range (ψ.symm ∘ c' i)) = range (range ∘
        imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE c) := fun {c c'} e => by
    have h := range_range_eq_of_inclusion n.diagram.isDiagram.complexStructure.isEmbedding.injective
      (h := id) rfl e
    refine Eq.trans ?_ (range_imageCircles (P := AnalyticBridge.pointed n.diagram hd)
      (Φ := ψ.symm) hE c)
    have h' := congrArg (fun s => (ψ.symm '' ·) '' s) h
    simp only [← range_comp] at h'
    simp only [comp_def, ← range_comp] at h' ⊢
    exact h'
  exact C.setting ((isOver_self hd).isSetting hχ hs) (Fin.forall_fin_two.2 hF)
    (Fin.forall_fin_two.2 ⟨key ha, key hb⟩)

variable (hn : n.diagram.IsAdmissibleFor f s)

include hQ C hχ hψ hk hm hn in
/-- The surface of the analytic diagram is marked by the diagram with these circles. -/
theorem isDiagramMarking_own : ∃ hx, IsDiagramMarking
    (withCircles (isDiagramFamily_own (hd := hd) hk hm hE).1
      (isDiagramFamily_own (hd := hd) hk hm hE).2 hx) n.diagram ψ := by
  have hk' : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have hs := setting_own hk hm hE hχ C f hn
  refine ⟨(hQ.isSided hs).choose.crosses 0 1 (by decide), hψ, fun j => Subsingleton.elim m j ▸ hm,
    ?_, ?_⟩
  · exact range_range_symm_comp ψ.symm.toEquiv (range_imageCircles
      (P := AnalyticBridge.pointed n.diagram hd) (Φ := ψ.symm) hE n.diagram.lower)
  · exact range_range_symm_comp ψ.symm.toEquiv (range_imageCircles
      (P := AnalyticBridge.pointed n.diagram hd) (Φ := ψ.symm) hE n.diagram.upper)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hψ hk hm in
/-- There are data with the open set and the metric of the diagram. -/
theorem exists_ownData {ha : IsDiagramFamily E
      (imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.lower)}
    {hb : IsDiagramFamily E
      (imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.upper)} {hx} :
    ∃ A : AnalyticData (withCircles ha hb hx),
      HEq (markedData (D := withCircles ha hb hx) ⟨n.diagram.Surface, ψ, hψ⟩ A).nearDiagonal
        n.diagram.nearDiagonal ∧
      HEq (markedData (D := withCircles ha hb hx) ⟨n.diagram.Surface, ψ, hψ⟩ A).metric
        n.diagram.metric :=
  exists_markedData_heq (markedDiagram_imageCircles hψ hk hm hE) (AnalyticBridge.data n.diagram hd)

/-- **The vertex on the surface of `n`**: its circles are those of the diagram. -/
def ownVertex : CircleVertex m f S Q a₀ b₀ where
  lower := imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.lower
  upper := imageCircles (P := AnalyticBridge.pointed n.diagram hd) ψ.symm hE n.diagram.upper
  isLower := (isDiagramFamily_own (hd := hd) hk hm hE).1
  isUpper := (isDiagramFamily_own (hd := hd) hk hm hE).2
  crosses := (isDiagramMarking_own hψ hk hm hE hχ C hQ hn).choose
  related_lower := C.lower .refl (isDiagramFamily_own (hd := hd) hk hm hE).1
    (range_imageCircles (P := AnalyticBridge.pointed n.diagram hd) hE _)
  related_upper := C.upper .refl (isDiagramFamily_own (hd := hd) hk hm hE).2
    (range_imageCircles (P := AnalyticBridge.pointed n.diagram hd) hE _)
  isSetting := setting_own hk hm hE hχ C f hn
  surface := ⟨n.diagram.Surface, ψ, hψ⟩
  path := ⟨(exists_ownData (hd := hd) hψ hk hm hE).choose,
    castPath (S := n.diagram.Surface) hE.symm n.path,
    (AnalyticData.isPath_iff_of_heq (markedDiagram_imageCircles hψ hk hm hE)
      (A' := AnalyticBridge.data n.diagram hd) (exists_ownData (hd := hd) hψ hk hm hE).choose_spec.1
      (exists_ownData (hd := hd) hψ hk hm hE).choose_spec.2 (castPath_heq hE.symm n.path)).2
        n.mem_generic.1,
    ((isDiagramMarking_own hψ hk hm hE hχ C hQ hn).choose_spec.exists_vertexData.choose_spec _).2⟩

/-- Its data are those of the diagram. -/
theorem heq_ownVertex : HEq (markedData (D := withCircles (ownVertex hψ hk hm hE hχ C hQ hn).isLower
      (ownVertex hψ hk hm hE hχ C hQ hn).isUpper (ownVertex hψ hk hm hE hχ C hQ hn).crosses)
        ⟨n.diagram.Surface, ψ, hψ⟩ (ownVertex hψ hk hm hE hχ C hQ hn).path.1).nearDiagonal
      n.diagram.nearDiagonal ∧
    HEq (markedData (D := withCircles (ownVertex hψ hk hm hE hχ C hQ hn).isLower
      (ownVertex hψ hk hm hE hχ C hQ hn).isUpper (ownVertex hψ hk hm hE hχ C hQ hn).crosses)
        ⟨n.diagram.Surface, ψ, hψ⟩ (ownVertex hψ hk hm hE hχ C hQ hn).path.1).metric
      n.diagram.metric :=
  (exists_ownData (hd := hd) hψ hk hm hE).choose_spec

/-- **It is the reading of `n`.** -/
theorem isReadVertex_ownVertex : IsReadVertex n ψ (ownVertex hψ hk hm hE hχ C hQ hn) where
  marking := (isDiagramMarking_own hψ hk hm hE hχ C hQ hn).choose_spec
  mem x _ hy := C.mem (FloerAnalysis.Isotopy.isDiagramFamily_lower _)
    (FloerAnalysis.Isotopy.isDiagramFamily_upper _) (AnalyticBridge.pointed n.diagram hd).transverse
    .refl .refl (isDiagramFamily_own hk hm hE).1 (isDiagramFamily_own hk hm hE).2
    (range_imageCircles (P := AnalyticBridge.pointed n.diagram hd) hE _)
    (range_imageCircles (P := AnalyticBridge.pointed n.diagram hd) hE _) x.1.2 x.2
    (Carries.symm (h := ψ.toHomeomorph) hy)
  path := ⟨Homeomorph.refl _, ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl,
    (isDiagramMarking_own hψ hk hm hE hχ C hQ hn).choose_spec.intertwinesPaths n.path⟩

variable (hs : n.diagram.IsAdmissibleFor .minus s) {L : NeckPlace E}
  {N₂ : NeckPlace (AnalyticBridge.pointed n.diagram hd)} (hL : IsMatched L.coord N₂.coord ψ)
  (hN₂ : N₂.IsQuiet (AnalyticBridge.data n.diagram hd))

include hL hs hN₂ in
/-- **The vertex is standard on the disc.** -/
theorem isGood_ownVertex : (ownVertex hψ hk hm hE hχ C hQ hn).IsGood L where
  lower i t h := by
    refine disjoint_left.1 N₂.disjoint (hL.mem_source _ h) (.inl (.inl ?_))
    exact mem_iUnion.2 ⟨_, t, (ψ.apply_symm_apply _).symm⟩
  upper i t h := by
    refine disjoint_left.1 N₂.disjoint (hL.mem_source _ h) (.inl (.inr ?_))
    exact mem_iUnion.2 ⟨_, t, (ψ.apply_symm_apply _).symm⟩
  strong := setting_own hk hm hE hχ C .minus hs
  isKeptBy x hx u := ModuliTransport.mfderiv_real_smul_I (hL.mdifferentiableAt hx) u
  isQuiet := by
    rintro x ⟨a, ha, haL⟩
    have h := forall_mem_of_heq hE (heq_ownVertex hψ hk hm hE hχ C hQ hn).1 hN₂
    rw [nearDiagonal_markedData] at h
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    obtain ⟨x', hx', e⟩ := h (SymmetricProductSpace.mk (ψ ∘ p))
      ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, hL.mem_source _ haL⟩
    exact (SymFamily.symmetricHomeomorph ψ).injective (e.trans
      (SymFamily.symmetricMap_mk ψ p).symm) ▸ hx'

end FurtherProofs.FloerNaturality
