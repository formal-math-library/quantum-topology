/-
The spheres with Hopf links in the bordism of an excision.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Copies
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Tube
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum

/-!
# Copies of the cylinder over the Hopf link

The cylinder over the copies of the three-sphere, without the tubes round the tori, consists of
copies of the cylinder over one three-sphere without one tube.

## Main result

* `FurtherProofs.TightWeb.IsHopfSum.exists_isCopies`
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.TightWeb

open Orbifold OrbifoldSpace
open InstantonKnot.Join (far)
open Join (tube polar)

/-- **The part of the spheres** consists of copies of a cylinder without a tube. -/
theorem IsHopfSum.exists_isCopies {Z ι Y : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [Nonempty ι]
    [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    {F₀ : QuaternionBundle T₀} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {o : Manifold.Orientation (𝓡 3) Z}
    {P : Z → Matrix (Fin 2) (Fin 2) ℂ} {U : ι → (Circle × Circle) × ℝ → Z} {a : Z → Y}
    {b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
    {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y}
    [OrbifoldSpace ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle)]
    {TS : MetricFrame ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle) 2} {G : QuaternionBundle TS}
    (hY : IsHopfSum F₀ o P U F a b u)
    (hd : IsLocallyDouble (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hG : G.cylinder.AgreesAlong F.toMetricBundle (u false)) (hu : (u false).source = univ)
    {H L : FloerSlice} {a₁ : H.Space → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {m₁ : H.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hH : IsDivision (fun _ : Unit => H) F₀ (fun _ => a₁) fun _ => m₁)
    {k : L.Space → (Circle × Circle) × Circle} {n : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hk : Join.IsRing (fun _ : ι => L) G (fun i x => (⟨i, (k x).1⟩, (k x).2)) fun _ => n)
    {Q : Bordism (Sum.elim (fun _ : ι => H) noSlice) (Sum.elim (fun _ : ι => H) fun _ : ι => L)}
    {c : OpenPartialHomeomorph Q.Space (ℝ × Y)} {S : Q.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hQ : Q.IsPart F.cylinder
      {q | (∃ i x, b i (a₁ x) = q.2) ∧ ∀ p, tube (u false) p = q → 1 < ‖toPlane p‖}
      (Sum.rec (fun i p => (p.1 - far, b i (a₁ p.2))) fun i => i.elim)
      (Sum.rec (fun i p => (p.1 + far, b i (a₁ p.2))) fun i p =>
        tube (u false) (polar false (fun x => (⟨i, (k x).1⟩, (k x).2)) (-(1 + p.1)⁻¹, p.2)))
      (Sum.rec (fun _ p => m₁ p.2) fun i => i.elim)
      (Sum.rec (fun _ p => m₁ p.2) fun _ p => n p.2) c S)
    {X : Bordism (fun _ : Unit => H) fun _ : Unit => H} (hX : X.IsCylinder) :
    ∃ (V : Bordism (Sum.elim (fun _ : Unit => H) noSlice) (Sum.elim (fun _ : Unit => H) noSlice))
      (R : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
        (Sum.elim (fun _ : Unit => H) fun _ : Unit => L))
      (C : Bordism (Sum.elim noSlice fun _ : Unit => L) (Sum.elim noSlice noSlice)) (left : _)
      (right : _) (e : _) (e' : _) (j : _) (W : _) (d : _) (S' : _),
      V.IsComposite R C left right e e' ∧
        (V.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism X j W ∧
          Q.IsCopies R d S' := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- one of the tori
  let O : Opens (Σ _ : ι, Circle × Circle) := ⟨range (Sigma.mk i₀), isOpen_range_sigmaMk⟩
  let s (z : Circle × Circle) : O := ⟨⟨i₀, z⟩, mem_range_self z⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (isCompact_range continuous_sigmaMk)
  have hO : Nonempty O := ⟨s 1⟩
  have hs (x : O) : s x.1.2 = x := by
    obtain ⟨_, z, rfl⟩ := x
    rfl
  let v := O.openPartialHomeomorphSubtypeCoe hO
  have hv : (G.onPart O).cylinder.AgreesAlong G.cylinder.toMetricBundle
      ((OpenPartialHomeomorph.refl ℝ).prod v) :=
    (G.isIdentification_onPart (O := O) (j := v) fun _ _ => rfl).agreesAlong.prod (τ := .refl ℝ)
      contDiffOn_id contDiffOn_id fun _ _ => by simp
  have hb (p : ℝ × O) : u false (p.1, p.2.1) = b i₀ (hopfCollar (p.2.1.2, p.1)) := by
    obtain ⟨x, _, z, rfl⟩ := p
    exact hY.apply_false x i₀ z
  -- its collar in the sphere
  obtain ⟨w, hw, hw', hG'⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    (F' := (G.onPart O).cylinder.toMetricBundle) (F := F₀.toMetricBundle)
    (f := fun p : ℝ × O => hopfCollar (p.2.1.2, p.1)) isOpen_univ (fun p _ q _ hpq => by
      have h1 := (u false).injOn (hu.ge trivial) (hu.ge trivial)
        ((hb p).trans ((congrArg (b i₀) hpq).trans (hb q).symm))
      exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)) fun p _ => by
        have h1 := ((hG.agreesAt (hu.ge trivial)).comp (hv.agreesAt (x := p) ⟨trivial, trivial⟩))
        have h2 : u false (p.1, p.2.1) ∈ (b i₀).target :=
          hb p ▸ (b i₀).map_source (hY.source_eq i₀ ▸ trivial)
        refine (MetricBundle.AgreesAt.comp (a := fun q : ℝ × O => u false (q.1, q.2.1))
          ((hY.agreesAlong i₀).symm.agreesAt h2) h1).congr (.of_forall fun q => ?_)
        exact ((congrArg (b i₀).symm (hb q)).trans
          ((b i₀).left_inv (hY.source_eq i₀ ▸ trivial))).symm
  -- the cylinder over one sphere
  have hk' : Join.IsRing (fun _ : Unit => L) (G.onPart O) (fun _ x => (s (k x).1, (k x).2))
      fun _ => n := by
    refine ⟨fun _ x => ?_, fun _ => hk.map_mul i₀, ?_, fun p => ?_⟩
    · obtain ⟨θ, h1, h2⟩ := hk.isCoveredAt i₀ x
      refine ⟨θ, h1, ((hv.symm.agreesAt ⟨trivial, ?_⟩).comp_isCoveredAt h2).congr
        (.of_forall fun z => Prod.ext rfl (v.left_inv (x := s (k z).1) trivial).symm)⟩
      exact (O.openPartialHomeomorphSubtypeCoe_target hO).ge (s (k x).1).2
    · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ hxy
      have h1 : (s (k x).1, (k x).2) = (s (k y).1, (k y).2) := hxy
      obtain ⟨⟩ := @hk.bijective.1 ⟨i₀, x⟩ ⟨i₀, y⟩ (congrArg (Prod.map Subtype.val id) h1)
      rfl
    · obtain ⟨⟨j, x⟩, hx⟩ := hk.bijective.2 (p.1.1, p.2)
      have h1 : ((⟨j, (k x).1⟩ : Σ _ : ι, Circle × Circle), (k x).2) = (p.1.1, p.2) := hx
      have h2 : (k x).1 = p.1.1.2 := congrArg (fun q => q.1.2) h1
      exact ⟨⟨(), x⟩, Prod.ext ((congrArg s h2).trans (hs p.1)) (Prod.ext_iff.1 h1).2⟩
  have : Nonempty L.Space := (hk.bijective.2 (⟨i₀, 1⟩, 1)).nonempty.map Sigma.snd
  have : Nonempty H.Space := (hH.bijective.2 (hopfCollar (1, 0))).nonempty.map Sigma.snd
  have h0 := Join.exists_lateTube hd.hasIndexStep hX hH hw hG' hk'
  obtain ⟨V, R, C, left, right, e, e', j, W, d, S', h1, h2, h3⟩ := h0
  -- the copies
  have hbi (i : ι) : F₀.cylinder.AgreesAlong F.cylinder.toMetricBundle
      ((OpenPartialHomeomorph.refl ℝ).prod (b i)) :=
    (hY.agreesAlong i).prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun _ _ => by simp
  have hbs (i : ι) (x) : x ∈ (b i).source := hY.source_eq i ▸ trivial
  have h4 (i : ι) : (OpenPartialHomeomorph.refl ℝ).prod (b i) ''
      {q | ∀ p, tube w p = q → 1 < ‖toPlane p‖} = {q | (∃ x, b i (a₁ x) = q.2) ∧
        ∀ p, tube (u false) p = q → 1 < ‖toPlane p‖} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, y⟩, hy, rfl⟩
      obtain ⟨⟨_, x⟩, hx⟩ := hH.bijective.2 y
      refine ⟨⟨x, congrArg (b i) hx⟩, ?_⟩
      rintro ⟨p, r, i', z⟩ hp
      have h6 : u false (r, ⟨i', z⟩) = b i y := (Prod.ext_iff.1 hp).2
      rw [hY.apply_false] at h6
      obtain rfl : i' = i := by
        by_contra hi
        exact disjoint_left.1 (hY.disjoint hi) ((b i').map_source (hbs i' _))
          (h6 ▸ (b i).map_source (hbs i _))
      exact hy (p, r, s z) (Prod.ext (Prod.ext_iff.1 hp).1
        ((hw' _).trans ((b i').injOn (hbs _ _) (hbs _ _) h6)))
    · rintro q ⟨⟨x, hx⟩, hq⟩
      refine ⟨(q.1, a₁ x), fun p hp => hq (p.1, p.2.1, ⟨i, p.2.2.1.2⟩) ?_, Prod.ext rfl hx⟩
      refine Prod.ext (Prod.ext_iff.1 hp).1 ((hY.apply_false _ i _).trans (Eq.trans ?_ hx))
      exact congrArg (b i) ((hw' _).symm.trans (Prod.ext_iff.1 hp).2)
  obtain ⟨S'', h5⟩ := hQ.exists_isCopies (L := R) (V := fun i => {q | (∃ x, b i (a₁ x) = q.2) ∧
    ∀ p, tube (u false) p = q → 1 < ‖toPlane p‖}) (fun i j hij => disjoint_left.2
      fun q ⟨⟨x, hx⟩, _⟩ ⟨⟨y, hy⟩, _⟩ => disjoint_left.1 (hY.disjoint hij)
        (hx ▸ (b i).map_source (hbs i _)) (hy ▸ (b j).map_source (hbs j _)))
    (by ext q; simp) fun i => (h3.trans (hbi i).isPositive (fun _ _ _ => rfl) (hbi i).isCovered
      fun q _ => ⟨trivial, hbs i q.2⟩).congr (h4 i)
        (Sum.rec (fun _ _ _ => rfl) fun k => k.elim) (Sum.rec (fun _ _ _ => rfl) fun _ p _ =>
          Prod.ext rfl ((congrArg (b i) (hw' _)).trans (hY.apply_false _ i _).symm))
        (Sum.rec (fun _ _ => rfl) fun k => k.elim) (Sum.rec (fun _ _ => rfl) fun _ _ => rfl)
  exact ⟨V, R, C, left, right, e, e', j, W, _, S'', h1, h2, h5⟩

end FurtherProofs.TightWeb
