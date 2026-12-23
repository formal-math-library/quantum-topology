/-
The identifications of the complexes of all paths over all marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.PathFamily

/-!
# Transport between all paths

The complexes of the paths of one pointed diagram, for all analytic data and over all marked
surfaces, are identified with each other in the homotopy category, without monodromy: every marked
surface is joined to the surface of the diagram by a canonical path.

## Main definitions

* `FurtherProofs.FloerNaturality.transport`: the identification of two paths.

## Main results

* `FurtherProofs.FloerNaturality.transport_trans`: the identifications compose.
* `FurtherProofs.FloerNaturality.transport_eq_pathIso`: over one marked surface they are the
  classes of continuation maps.
* `FurtherProofs.FloerNaturality.transport_eq_eqToIso`: along continuous paths over a curve of
  marked surfaces they are identities.
* `FurtherProofs.FloerNaturality.transport_comp`: coherent maps commute with them.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Isomorphisms from one object that are equal up to the other object differ by an identity. -/
theorem exists_symm_trans_eq {C : Type*} [Category C] {A B B' : C} {e : A ≅ B} {e' : A ≅ B'}
    (h : (⟨B, e⟩ : Σ Z : C, A ≅ Z) = ⟨B', e'⟩) : ∃ h : B = B', e.symm ≪≫ e' = eqToIso h := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  exact ⟨rfl, by rw [eq_of_heq h, Iso.symm_self_id, eqToIso_refl]⟩

/-- Morphisms that correspond to one morphism correspond to each other. -/
theorem symm_trans_comp_eq {C : Type*} [Category C] {A₀ A A' B₀ B B' : C} {e : A₀ ≅ A}
    {e' : A₀ ≅ A'} {g : B₀ ≅ B} {g' : B₀ ≅ B'} {φ₀ : A₀ ⟶ B₀} {φ : A ⟶ B} {φ' : A' ⟶ B'}
    (h : e.hom ≫ φ = φ₀ ≫ g.hom) (h' : e'.hom ≫ φ' = φ₀ ≫ g'.hom) :
    (e.symm ≪≫ e').hom ≫ φ' = φ ≫ (g.symm ≪≫ g').hom := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, h', Iso.inv_comp_eq, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, h, Category.assoc, Iso.hom_inv_id_assoc]

/-- Between complexes on the same chains an identity of objects is the class of the identity. -/
theorem exists_eqToHom_eq {G R : Type} [CommRing R] {L : Set ℤ} {a b : G → G → ℤ → R}
    (h : VariableComplex.ofCoefficients a L = .ofCoefficients b L) :
    ∃ hφ, eqToHom h = VariableComplex.homMk (C := .ofCoefficients a L) (C' := .ofCoefficients b L)
      (LinearMap.id (R := R) (M := G × L →₀ R)) hφ := by
  have key : ∀ (δ δ' : Module.End R (G × L →₀ R))
      (h : (⟨G × L →₀ R, lowerLevel R G L, δ⟩ : VariableComplex.{0, 0} R) =
        ⟨G × L →₀ R, lowerLevel R G L, δ'⟩),
      ∃ hφ, eqToHom h = VariableComplex.homMk (C := ⟨G × L →₀ R, lowerLevel R G L, δ⟩)
        (C' := ⟨G × L →₀ R, lowerLevel R G L, δ'⟩)
        (LinearMap.id (R := R) (M := G × L →₀ R)) hφ := by
    intro δ δ' h
    obtain rfl : δ = δ' := eq_of_heq (VariableComplex.mk.inj h).2.2.2.2
    exact ⟨.id, rfl⟩
  exact key _ _ h

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set D.Generator} (m : Fin D.k)
  (f : Flavour) (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

/-- Smooth families of marked surfaces are plots. -/
theorem isPlot_pathFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : E → MarkedSurface D.Surface} (hX : IsSurfaceFamily univ fun b => (X b).map) :
    (pathFamily m f hk hS hord).IsPlot X := by
  intro b₀
  obtain ⟨A, -⟩ := exists_forall_nearDiagonal_subset (Empty.elim : Empty → AnalyticData D)
  obtain ⟨J, hJ⟩ := exists_lowPath_family (A := A) (p := 3) (S := S) (by norm_num)
    ENNReal.ofNat_ne_top hk (fun x hx y h => (hS x y h).1 hx) hord hX b₀
  exact ⟨fun b => ⟨A, J b⟩, hJ.mono fun b hb c hc hcb => ⟨A, fun t => J (c t), rfl, hb c hc hcb⟩⟩

/-- Every marked surface is joined to the surface of the diagram. -/
theorem isCone_pathFamily : (pathFamily m f hk hS hord).IsCone (MarkedSurface.refl D.Surface)
    fun Z t => Z.cone t where
  zero Z := Z.cone_zero
  one Z := Z.cone_one
  isPlot Z := isPlot_pathFamily m f hk hS hord
    ((MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => Z) (Z.isSurfaceFamily_const univ)).comp
      (c := fun t : ℝ => ((0 : ℝ), t)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ => ⟨mem_univ _, mem_univ _⟩)

include hk hS hord in
/-- The surface of the diagram has a path that is continuous as a constant family. -/
theorem exists_basePath : ∃ r : PathDatum S (MarkedSurface.refl D.Surface),
    IsContinuousDatum (fun _ => MarkedSurface.refl D.Surface) fun _ => r := by
  have m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  obtain ⟨r, hr⟩ := isPlot_pathFamily m Flavour.minus hk hS hord
    (X := fun _ : ℝ => MarkedSurface.refl D.Surface)
    ((MarkedSurface.refl D.Surface).isSurfaceFamily_const univ) 0
  exact ⟨r 0, hr.self_of_nhds (fun _ => 0) contDiff_const rfl⟩

/-- The path over the surface of the diagram. -/
def basePath : PathDatum S (MarkedSurface.refl D.Surface) := (exists_basePath hk hS hord).choose

/-- The identifications with the complex of the path over the surface of the diagram. -/
def baseIso {X : MarkedSurface D.Surface} (r : PathDatum S X) :
    lowComplex m f S (MarkedSurface.refl D.Surface) (basePath hk hS hord).2.1 ≅
      lowComplex m f S X r.2.1 :=
  ((isCone_pathFamily m f hk hS hord).exists_isConeIso (basePath hk hS hord)).choose X r

/-- They are compatible along the canonical paths. -/
theorem isConeIso_baseIso : CoherentFamily.IsConeIso (isCone_pathFamily m f hk hS hord)
    (basePath hk hS hord) fun _ r => baseIso m f hk hS hord r :=
  ((isCone_pathFamily m f hk hS hord).exists_isConeIso (basePath hk hS hord)).choose_spec

variable {X Y Z : MarkedSurface D.Surface}

/-- **The identification of two paths** over any marked surfaces. -/
def transport (r : PathDatum S X) (q : PathDatum S Y) :
    lowComplex m f S X r.2.1 ≅ lowComplex m f S Y q.2.1 :=
  (baseIso m f hk hS hord r).symm ≪≫ baseIso m f hk hS hord q

/-- The identifications compose. -/
theorem transport_trans (r : PathDatum S X) (q : PathDatum S Y) (p : PathDatum S Z) :
    transport m f hk hS hord r q ≪≫ transport m f hk hS hord q p =
      transport m f hk hS hord r p := by
  simp [transport]

/-- Over one marked surface the identifications are the classes of continuation maps. -/
theorem transport_eq_pathIso (r q : PathDatum S X) :
    transport m f hk hS hord r q = pathIso m f hk (hord.isDiscSetting hS) r q := by
  have h := CoherentFamily.IsConeIso.trans_iso (hcone := isCone_pathFamily m f hk hS hord)
    (isConeIso_baseIso m f hk hS hord) r q
  rw [transport]
  exact (congrArg ((baseIso m f hk hS hord r).symm ≪≫ ·) h.symm).trans
    (Iso.symm_self_id_assoc _ _)

/-- Along continuous paths over a curve of marked surfaces the identifications are identities. -/
theorem transport_eq_eqToIso {c : ℝ → MarkedSurface D.Surface} {r : ∀ t, PathDatum S (c t)}
    (hr : ∀ t₀, IsContinuousDatum (fun t => c (t₀ + t)) fun t => r (t₀ + t)) (t t' : ℝ) :
    ∃ h : lowComplex m f S (c t) (r t).2.1 = lowComplex m f S (c t') (r t').2.1,
      transport m f hk hS hord (r t) (r t') = eqToIso h := by
  have hc : IsSurfaceFamily univ fun t => (c t).map := by
    obtain ⟨A, q, -, hq⟩ := hr 0
    have key : ∀ c' : ℝ → MarkedSurface D.Surface, c' = c →
        (IsSurfaceFamily univ fun t => (c' t).map) → IsSurfaceFamily univ fun t => (c t).map := by
      rintro _ rfl h
      exact h
    exact key _ (funext fun t => congrArg c (zero_add t)) hq.isSurfaceFamily
  exact exists_symm_trans_eq (CoherentFamily.IsConeIso.eq_of_isContinuous
    (hcone := isCone_pathFamily m f hk hS hord) (isConeIso_baseIso m f hk hS hord)
    (exists_basePath hk hS hord).choose_spec
    (isPlot_pathFamily m f hk hS hord (X := fun b : ℝ × ℝ => (c b.1).cone b.2)
      (univ_prod_univ ▸ MarkedSurface.isSurfaceFamily_cone hc)) hr t t')

/-- **Along continuous paths** over a curve of marked surfaces the identifications are the classes
of the identity of the chains. -/
theorem transport_eq_homMk_id {c : ℝ → MarkedSurface D.Surface} {r : ∀ t, PathDatum S (c t)}
    (hr : ∀ t₀, IsContinuousDatum (fun t => c (t₀ + t)) fun t => r (t₀ + t)) (t t' : ℝ) :
    ∃ h, (transport m f hk hS hord (r t) (r t')).hom =
      VariableComplex.homMk (C := lowComplex m f S (c t) (r t).2.1)
        (C' := lowComplex m f S (c t') (r t').2.1)
        (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) h := by
  obtain ⟨h, e⟩ := transport_eq_eqToIso m f hk hS hord hr t t'
  obtain ⟨hφ, h'⟩ := exists_eqToHom_eq h
  exact ⟨hφ, (congrArg Iso.hom e).trans h'⟩

/-- **Coherent maps commute with the identifications.** -/
theorem transport_comp {N : ℕ} {M : MultiDiagram N} {i j i' j' : Fin N} {hij : i ≠ j}
    {hij' : i' ≠ j'} {S : Set (M.Generator i j)} {S' : Set (M.Generator i' j')} {m : Fin M.k}
    {f : Flavour} {hk : M.k = 1} {hS : IsClassClosed (M.pair i j hij) S}
    {hord : HasDomainOrder (M.pair i j hij) S} {hS' : IsClassClosed (M.pair i' j' hij') S'}
    {hord' : HasDomainOrder (M.pair i' j' hij') S'}
    {φ : ∀ (Z : MarkedSurface M.Surface) (r : PathDatum (D := M.pair i j hij) S Z)
      (q : PathDatum (D := M.pair i' j' hij') S' Z),
      lowComplex (D := M.pair i j hij) m f S Z r.2.1 ⟶
        lowComplex (D := M.pair i' j' hij') m f S' Z q.2.1}
    (hφ : (pathFamily (D := M.pair i j hij) m f hk hS hord).IsCoherentMap
      (pathFamily (D := M.pair i' j' hij') m f hk hS' hord') φ) {X Y : MarkedSurface M.Surface}
    (r : PathDatum (D := M.pair i j hij) S X) (r' : PathDatum (D := M.pair i j hij) S Y)
    (q : PathDatum (D := M.pair i' j' hij') S' X) (q' : PathDatum (D := M.pair i' j' hij') S' Y) :
    (transport (D := M.pair i j hij) m f hk hS hord r r').hom ≫ φ Y r' q' =
      φ X r q ≫ (transport (D := M.pair i' j' hij') m f hk hS' hord' q q').hom :=
  symm_trans_comp_eq
    (hφ.comp_coneIso (hF := isCone_pathFamily (D := M.pair i j hij) m f hk hS hord)
      (hG := isCone_pathFamily (D := M.pair i' j' hij') m f hk hS' hord')
      (isConeIso_baseIso (D := M.pair i j hij) m f hk hS hord)
      (isConeIso_baseIso (D := M.pair i' j' hij') m f hk hS' hord') X r q)
    (hφ.comp_coneIso (hF := isCone_pathFamily (D := M.pair i j hij) m f hk hS hord)
      (hG := isCone_pathFamily (D := M.pair i' j' hij') m f hk hS' hord')
      (isConeIso_baseIso (D := M.pair i j hij) m f hk hS hord)
      (isConeIso_baseIso (D := M.pair i' j' hij') m f hk hS' hord') Y r' q')

end FurtherProofs.FloerNaturality
