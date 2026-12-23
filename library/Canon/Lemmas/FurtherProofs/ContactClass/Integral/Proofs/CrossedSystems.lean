/-
Systems of orientations of a diagram and of its model with a crossing added.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedDomains
import Canon.Lemmas.FloerApplications.ContactIndependence.BorderImages
import Canon.Lemmas.FloerAnalysis.Stab.ModelClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.Partners

/-!
# Systems of orientations and an added crossing

The model of a stabilisation has one point more in each tuple, the crossing of the two new circles.
A disc whose boundary is that of a disc of the diagram with this point added has the old domain on
the old surface, up to a constant.  So if one pair of systems of orientations gives equal signs to
such discs, every system and its partner do.

## Main definitions and results

* `FurtherProofs.ContactClass.addCrossing`: the map that adds the point.
* `FurtherProofs.ContactClass.exists_domain_eq_of_isBorderImage`: the domains.
* `FurtherProofs.ContactClass.orientsImages_addCrossing`: the partners.
-/

open scoped Manifold ContDiff
open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Stab Supplements.ContactIndependence
open FloerAnalysis.Degeneration (Cls)

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

variable (hc hdis) in
/-- The tuple on the model with the crossing of the new circles added. -/
def addCrossing (x : SymmetricProductSpace D.Surface D.d) :
    SymmetricProductSpace (modelDiagram D c hc hdis).Surface (modelDiagram D c hc hdis).d :=
  gluePoint (oldPiece c) (x, newMap c (AngleTorus.mk 1 1))

variable (hc hdis) in
/-- The circles of the model are the old ones and a pair that meets once. -/
theorem isAppendedPair_model : IsAppendedPair (oldPiece c) (torusBand c)
    (range (newMap c ∘ torusLower)) (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1))
    D.lower D.upper (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hband : ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
      range (newMap c ∘ δ) ⊆ torusBand c := fun hδ =>
    range_subset_iff.2 fun t => newMap_mem_torusBand c hc (hδ t)
  have hrange : ∀ (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus),
      range (range ∘ modelCircles D c γ δ) =
        insert (range (newMap c ∘ δ)) (range fun i => oldPiece c '' range (γ i)) := fun γ δ => by
    rw [← Fin.range_cons, ← (finRotate (D.d + 1)).surjective.range_comp (Fin.cons _ _)]
    exact congrArg range (funext fun i => range_modelCircles γ δ i)
  exact
    { contMDiffOn := (contMDiffOn_oldPiece c).1
      contMDiffOn_symm := (contMDiffOn_oldPiece c).2
      isOpen := isOpen_torusBand c
      disjoint := disjoint_oldPiece_torusBand c
      lower_new := hband fun t => (mk_notMem_torusCoord_source t).1
      upper_new := hband fun t => (mk_notMem_torusCoord_source t).2
      inter_eq := by
        refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩)
        rintro _ ⟨⟨t, rfl⟩, s, hs⟩
        have h := (newMap c).injOn (torusCircles_subset_source c hc (Or.inr ⟨s, rfl⟩))
          (torusCircles_subset_source c hc (Or.inl ⟨t, rfl⟩)) hs
        obtain rfl : (1 : Circle) = t := congrArg Prod.fst h
        exact rfl
      lower_source := hls
      upper_source := hus
      lower_eq := hrange D.lower torusLower
      upper_eq := hrange D.upper torusUpper }

/-- **The domain** of a disc that has at the border the crossing added is the old one on the old
surface, up to a constant. -/
theorem exists_domain_eq_of_isBorderImage {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    {ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
      (modelGenerator hc hdis x) (modelGenerator hc hdis y)}
    {r : StripRep D.d (SymmetricProductSpace D.Surface D.d)}
    {r' : StripRep (modelDiagram D c hc hdis).d
      (SymmetricProductSpace (modelDiagram D c hc hdis).Surface (modelDiagram D c hc hdis).d)}
    {κ : Fin D.d ↪ Fin (modelDiagram D c hc hdis).d} (hr : r.IsOver φ) (hr' : r'.IsOver ψ)
    (him : IsBorderImage (addCrossing hc hdis) κ r r') {F : D.Surface → ℤ} {G : ModelSurface c → ℤ}
    (hF : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F)
    (hG : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ G) :
    ∃ n : ℤ, ∀ p ∈ (oldPiece c).source ∩ offCurves (range ∘ D.lower) (range ∘ D.upper),
      G (oldPiece c p) = F p + n := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨φ₀, F₀, n, hF₀, hold, -⟩ := exists_class_of_model hG
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨v, hv, rfl, hrv⟩, -⟩ := hr'
  obtain ⟨m, hm⟩ := (isAppendedPair_model hc hdis).exists_domain_eq_add D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (modelDiagram D c hc hdis).isCurveFamily_lower
    (modelDiagram D c hc hdis).isCurveFamily_upper hu hv
    (fun z hz => him.eq_on_circle hu hv rfl rfl hru hrv hz) hF hG
    (fun p hp => hF₀.eventually_eq D.isCurveFamily_lower D.isCurveFamily_upper hp)
    fun p hp hpo => hold p (oldPiece_source_subset c hp) hpo
  exact ⟨m + n, fun p hp => (hold p (oldPiece_source_subset c hp.1) hp.2).trans (by
    rw [hm p hp.2, add_assoc])⟩

/-- **Partners orient images alike**: if one pair of systems of orientations gives equal signs to
discs with the crossing added at the border, each pair with equal ratios does. -/
theorem orientsImages_addCrossing {o õ : TamedOrientations D}
    {o' õ' : TamedOrientations (modelDiagram D c hc hdis)}
    (h : OrientsImages (addCrossing hc hdis) (complexStructurePath _) (complexStructurePath _) o o')
    (hr : HaveEqualRatios (modelGenerator hc hdis) (oldPiece c)
      ((oldPiece c).source ∩ offCurves (range ∘ D.lower) (range ∘ D.upper)) o õ o' õ') :
    OrientsImages (addCrossing hc hdis) (complexStructurePath _) (complexStructurePath _) õ õ' := by
  intro x y x' y' hx hy φ ψ κ r r' b hφ hψ him hsp hb hb'
  obtain rfl : modelGenerator hc hdis x = x' := Subtype.ext hx
  obtain rfl : modelGenerator hc hdis y = y' := Subtype.ext hy
  obtain ⟨F, hF⟩ := FloerAnalysis.exists_isDomain φ
  obtain ⟨G, hG⟩ := FloerAnalysis.exists_isDomain ψ
  obtain ⟨n, hn⟩ := exists_domain_eq_of_isBorderImage hφ hψ him hF hG
  obtain ⟨η, h1, h2⟩ := hr x y φ ψ F G n hF hG hn
  have hJ := isTamedPath_complexPath D
  have hJ' := isTamedPath_complexPath (modelDiagram D c hc hdis)
  exact (h2 _ r' hJ' hψ _ hb').trans ((congrArg _ (h x y _ _ hx hy φ ψ κ r r' b hφ hψ him hsp hb
    hb')).trans (h1 _ r hJ hφ b hb).symm)

end FurtherProofs.ContactClass

end
