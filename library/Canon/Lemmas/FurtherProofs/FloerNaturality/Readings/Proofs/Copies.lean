/-
Biholomorphic marked surfaces have the same complexes.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths
import Canon.Lemmas.Sutured.PathClamp

/-!
# Biholomorphic marked surfaces

Two marked surfaces may differ only in the names of their points: a biholomorphism carries the one
marking to the other.  When it also carries a path over the first surface to a path over the second
one, the complexes of the two paths are the same, and so is their identification.

## Main definition

* `FurtherProofs.FloerNaturality.IsCopy`: the copies of a path over other marked surfaces.

## Main results

* `FurtherProofs.FloerNaturality.isContinuousCurve_of_isCopy`: all choices of copies are
  continuous.
* `FurtherProofs.FloerNaturality.transport_eq_homMk_id_of_intertwinesPaths`: the identification of
  the complexes is the class of the identity of the chains.
-/

open CategoryTheory Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FurtherTheory.FloerNaturality FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S] {Z Z' : MarkedSurface S}
  {d : ℕ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z.Carrier d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z'.Carrier d)}

/-- The path `J'` over the marked surface `Z'` is a *copy* of the path `J` over `Z`: a
biholomorphism carries the one to the other, and the markings to each other. -/
def IsCopy (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z.Carrier d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z'.Carrier d)) : Prop :=
  ∃ σ : Z.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z'.Carrier, (∀ p, σ (Z.map p) = Z'.map p) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (realDiffeomorph (Transport.symMap (d := d) σ)) x (J s x v) =
      J' s (Transport.symMap σ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (realDiffeomorph (Transport.symMap (d := d) σ)) x v)

variable (J) in
/-- Every path is a copy of itself. -/
theorem IsCopy.refl : IsCopy J J := by
  refine ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun s _ x v => ?_⟩
  have h : (realDiffeomorph (Transport.symMap (d := d) (Diffeomorph.refl 𝓘(ℂ) Z.Carrier ∞)) :
      SymmetricProductSpace Z.Carrier d → _) = id := funext fun x => SymmetricProductSpace.map_id' x
  have hd : ∀ w : Fin d → ℂ, (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (realDiffeomorph (Transport.symMap (d := d) (Diffeomorph.refl 𝓘(ℂ) Z.Carrier ∞))) x w) =
        w := fun w => by
    rw [h, mfderiv_id]
    rfl
  have key : ∀ y y' : SymmetricProductSpace Z.Carrier d, y = y' → ∀ w : Fin d → ℂ,
      (show Fin d → ℂ from J s y w) = J s y' w := by
    rintro y _ rfl w
    rfl
  exact (hd _).trans ((key _ _ (congrFun h x).symm _).trans (congrArg _ (hd v).symm))

/-- A biholomorphism that carries the markings and the paths to each other gives a copy. -/
theorem IsCopy.of_intertwinesPaths {κ : Z.Carrier ≃ₜ Z'.Carrier}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hmap : ∀ p, κ (Z.map p) = Z'.map p) (hJ : IntertwinesPaths κ J J') : IsCopy J J' := by
  let σ : Z.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z'.Carrier :=
    ⟨κ.toEquiv, (Transport.contMDiff_omega hκ.1).of_le le_top,
      (Transport.contMDiff_omega hκ.2).of_le le_top⟩
  obtain ⟨F, hF, hFJ⟩ := hJ
  obtain rfl : F = Transport.symMap (d := d) σ := funext fun q =>
    ((Conjugation.carries_iff_eq κ q (F q)).1 (hF q)).symm
  exact ⟨σ, hmap, hFJ⟩

variable [RiemannSurface S]

omit [Nonempty S] in
/-- Marked surfaces that are biholomorphic to one of them form a smooth family. -/
theorem isSurfaceFamily_of_forall_exists {c : ℝ → MarkedSurface S}
    (hc : ∀ t, ∃ σ : Z.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (c t).Carrier, ∀ p, σ (Z.map p) = (c t).map p) :
    IsSurfaceFamily univ fun t => (c t).map where
  det_pos t _ p := (c t).isOrientationPreservingOn p (mem_univ p)
  exists_structure p₀ := by
    obtain ⟨α, hα, h⟩ := (Z.isSurfaceFamily_const (univ : Set ℝ)).exists_structure p₀
    refine ⟨α, hα, fun t ht z hz => ?_⟩
    obtain ⟨σ, hσ⟩ := hc t
    have hz' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z.map ∘ (chartAt ℂ p₀).symm) z :=
      (Z.map.mdifferentiable (by simp) _).comp z
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p₀)).contMDiffAt
          ((chartAt ℂ p₀).open_target.mem_nhds hz)).mdifferentiableAt (by simp))
    have key : ∀ v : ℂ,
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((c t).map ∘ (chartAt ℂ p₀).symm) z v) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Transport.realMap σ) (Z.map ((chartAt ℂ p₀).symm z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z.map ∘ (chartAt ℂ p₀).symm) z v) := fun v => by
      rw [show (c t).map ∘ (chartAt ℂ p₀).symm =
        Transport.realMap σ ∘ Z.map ∘ (chartAt ℂ p₀).symm from funext fun w => (hσ _).symm]
      exact DFunLike.congr_fun (mfderiv_comp z
        ((Transport.realMap σ).mdifferentiable (by simp) _) hz') v
    exact (key _).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Transport.realMap σ)
      (Z.map ((chartAt ℂ p₀).symm z))) (h t ht z hz)).trans
        ((Transport.mfderiv_realMap_mul_I σ _ _).trans (congrArg (Complex.I * ·) (key 1)).symm))

variable {V : Set (SymmetricProductSpace S d)}

/-- **All choices of copies** are continuous. -/
theorem isContinuousCurve_of_isCopy (hV : IsOpen V) (hdiag : repeatedTuples S d ⊆ V)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {c : ℝ → MarkedSurface S}
    {K : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)}
    (hK : ∀ t, IsCopy J (K t))
    (hKV : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c t).map '' V, ∀ v : Fin d → ℂ,
      K t s x v = complexStructurePath (SymmetricProductSpace (c t).Carrier d) s x v) :
    IsContinuousCurve V c K := by
  refine isContinuousCurve_of_dependsSmoothly hV hdiag
    (isSurfaceFamily_of_forall_exists fun t => (hK t).imp fun σ h => h.1) hKV ?_
  have h0 : DependsSmoothly (E := Fin d → ℂ) (E' := fun _ : ℝ × ℝ => Fin d → ℂ)
      (Y := fun _ => SymmetricProductSpace Z.Carrier d) (fun _ => id) (fun p => J p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) univ := by
    refine ⟨fun p => J p.2, fun p _ z _ v => ?_, ?_⟩
    · rw [mfderiv_id]
      rfl
    · exact hJ.2.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
        fun q hq => ⟨hq.1.2, mem_univ _⟩
  obtain ⟨L, hL, hLs⟩ := h0.comp (E₁ := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
    (m := SymmetricProductSpace.map Z.map) (A₁ := (repeatedTuples S d)ᶜ) (mapsTo_univ _ _)
    (fun x hx => isLocalDiffeomorphAt_map Z.map hx) fun p _ z _ => mdifferentiableAt_id
  refine ⟨L, fun p hp z hz v => ?_, hLs⟩
  obtain ⟨σ, hσ, hσJ⟩ := hK p.1
  have hmap : (SymmetricProductSpace.map (c p.1).map : SymmetricProductSpace S d → _) =
      realDiffeomorph (Transport.symMap (d := d) σ) ∘ SymmetricProductSpace.map Z.map := by
    funext x
    obtain ⟨x, rfl⟩ := SymmetricProductSpace.mk_surjective x
    show _ = Transport.symMap σ _
    rw [SymmetricProductSpace.map_mk, SymmetricProductSpace.map_mk, Transport.symMap_mk]
    exact congrArg SymmetricProductSpace.mk (funext fun k => (hσ _).symm)
  have hc : ∀ w : Fin d → ℂ, (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.map (c p.1).map) z w) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (realDiffeomorph (Transport.symMap (d := d) σ))
        (SymmetricProductSpace.map Z.map z) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.map Z.map) z w) := fun w => by
    rw [hmap]
    exact DFunLike.congr_fun (mfderiv_comp z
      ((realDiffeomorph (Transport.symMap (d := d) σ)).mdifferentiable (by simp) _)
      ((isLocalDiffeomorphAt_map Z.map hz).mdifferentiableAt (by simp))) w
  have key : ∀ y y' : SymmetricProductSpace (c p.1).Carrier d, y = y' → ∀ w : Fin d → ℂ,
      (show Fin d → ℂ from K p.1 p.2 y w) = K p.1 p.2 y' w := by
    rintro y _ rfl w
    rfl
  refine (hc _).trans ((congrArg _ (hL p hp z hz v)).trans ((hσJ p.2 hp.2 _ _).trans ?_))
  exact (key _ _ (congrFun hmap z).symm _).trans (congrArg _ (hc v).symm)

end Surface

section Diagram

variable {D : PointedDiagram} {Z Z' : MarkedSurface D.Surface} {A : AnalyticData D}
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}
  {P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z'.Carrier D.d)}

/-- Copies of nearly symmetric paths are nearly symmetric, for the same data. -/
theorem IsCopy.isPath (h : IsCopy P P') (hP : (markedData Z A).IsPath P) :
    (markedData Z' A).IsPath P' := by
  obtain ⟨σ, hσ, hJ⟩ := h
  set Φ := realDiffeomorph (Transport.symMap (d := D.d) σ)
  have hE : EqOn (pullbackPath Φ P') P (Icc 0 1) := fun r hr => funext fun q =>
    ContinuousLinearMap.ext fun v => mfderiv_injective Φ q
      ((intertwines_pullbackPath Φ P' r q v).trans (hJ r hr q v).symm)
  obtain ⟨g', hg'⟩ := Transport.exists_isImageMetric σ (markedData Z A).metric
  have h1 := Transport.isNearlySymmetricPathFor_symMap hg' (intertwines_pullbackPath Φ P')
    (hP.congr hE)
  have hd : ∀ (x : D.Surface) (v : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z'.map x v) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Transport.realMap σ) (Z.map x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x v) := fun x v => by
    rw [show ⇑Z'.map = Transport.realMap σ ∘ Z.map from funext fun y => (hσ y).symm]
    exact DFunLike.congr_fun (mfderiv_comp x ((Transport.realMap σ).mdifferentiable (by simp) _)
      (Z.map.mdifferentiable (by simp) x)) v
  have key : ∀ y y' : Z'.Carrier, y = y' → ∀ v w : ℂ, g'.inner y v w = g'.inner y' v w := by
    rintro y _ rfl v w
    rfl
  have h2 : g' = (markedData Z' A).metric := eq_metric_markedData fun x v w =>
    (key _ _ (hσ x).symm _ _).trans ((congrArg₂ (fun p q : ℂ => g'.inner (σ (Z.map x)) p q)
      ((congrArg (Complex.I * ·) (hd x v)).trans (Transport.mfderiv_realMap_mul_I σ _ _).symm)
      (hd x w)).trans ((hg' _ _ _).trans (metric_markedData Z A x v w)))
  have h3 : Transport.symMap σ '' (markedData Z A).nearDiagonal =
      (markedData Z' A).nearDiagonal := by
    rw [nearDiagonal_markedData, nearDiagonal_markedData, image_image]
    refine image_congr fun x _ => ?_
    obtain ⟨x, rfl⟩ := SymmetricProductSpace.mk_surjective x
    refine (congrArg (Transport.symMap σ) (symmetricMap_mk Z.map x)).trans
      ((Transport.symMap_mk σ _).trans (Eq.trans ?_ (symmetricMap_mk Z'.map x).symm))
    exact congrArg SymmetricProductSpace.mk (funext fun k => hσ _)
  rw [h2, h3] at h1
  exact h1

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set D.Generator} (m : Fin D.k) (f : Flavour) (hk : D.k = 1)
  (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

/-- The identification with a copy of a path, for the same data, is the class of the identity. -/
theorem transport_eq_homMk_id_of_isCopy (q : LowPath A 3 S Z) (q' : LowPath A 3 S Z')
    (h : IsCopy q.1 q'.1) : ∃ hid, (transport m f hk hS hord ⟨A, q⟩ ⟨A, q'⟩).hom =
      VariableComplex.homMk (C := lowComplex m f S Z q.1) (C' := lowComplex m f S Z' q'.1)
        (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) hid := by
  obtain ⟨φ, h₀, h₁⟩ : ∃ φ : ℝ → {W : Σ Y : MarkedSurface D.Surface, LowPath A 3 S Y //
      IsCopy q.1 W.2.1}, φ 0 = ⟨⟨Z, q⟩, .refl q.1⟩ ∧ φ 1 = ⟨⟨Z', q'⟩, h⟩ := by
    classical
    exact ⟨fun t => if t ≤ 0 then ⟨⟨Z, q⟩, .refl q.1⟩ else ⟨⟨Z', q'⟩, h⟩, if_pos le_rfl,
      if_neg (not_le.2 one_pos)⟩
  have hcont : ∀ t₀, IsContinuousDatum (fun t => (φ (t₀ + t)).1.1)
      fun t => (⟨A, (φ (t₀ + t)).1.2⟩ : PathDatum S (φ (t₀ + t)).1.1) := fun t₀ =>
    ⟨A, fun t => (φ (t₀ + t)).1.2, rfl, isContinuousCurve_of_isCopy
      A.toNearlySymmetricData.isOpen_nearDiagonal A.toNearlySymmetricData.diagonal_subset q.2.1.1
      (fun t => (φ (t₀ + t)).2) fun t s hs x hx v =>
        (φ (t₀ + t)).1.2.2.1.2.1 s hs x (nearDiagonal_markedData _ A ▸ hx) v⟩
  have key := transport_eq_homMk_id m f hk hS hord (r := fun t => ⟨A, (φ t).1.2⟩) hcont 0 1
  rw [h₀, h₁] at key
  exact key

/-- **Biholomorphic marked surfaces have the same complexes**: the identification is the class of
the identity of the chains. -/
theorem transport_eq_homMk_id_of_intertwinesPaths {r : PathDatum S Z} {r' : PathDatum S Z'}
    {κ : Z.Carrier ≃ₜ Z'.Carrier}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hmap : ∀ p, κ (Z.map p) = Z'.map p) (hr : IntertwinesPaths κ r.2.1 r'.2.1) :
    ∃ hid, (transport m f hk hS hord r r').hom =
      VariableComplex.homMk (C := lowComplex m f S Z r.2.1) (C' := lowComplex m f S Z' r'.2.1)
        (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) hid := by
  have h := IsCopy.of_intertwinesPaths hκ hmap hr
  let q' : LowPath r.1 3 S Z' := ⟨r'.2.1, h.isPath r.2.2.1, r'.2.2.2⟩
  have e : transport m f hk hS hord ⟨r.1, q'⟩ r' = Iso.refl _ :=
    (transport_eq_pathIso m f hk hS hord _ _).trans
      (pathIso_data m f hk (hord.isDiscSetting hS) ⟨r.1, q'⟩ r'.2.2.1)
  obtain ⟨hid, h'⟩ := transport_eq_homMk_id_of_isCopy m f hk hS hord r.2 q' h
  refine ⟨hid, ?_⟩
  rw [← transport_trans m f hk hS hord r ⟨r.1, q'⟩ r', e]
  exact (congrArg Iso.hom (Iso.trans_refl _)).trans h'

end Diagram

end FurtherProofs.FloerNaturality
