import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsNatural

/-!
# Sections and transports on a Zariski open

A transport of a left fibration restricts to a Zariski open subprestack: a point deforms over a
constant base to one in the open and such a path does not leave it.  For transports that agree
strictly the map to sections is strictly natural in the generated left fibration.

## Main results

* `DerivedGeometry.exists_transport_of_isZariskiOpen`
* `InfinityCat.mappingFibration.toSections_precomp_of_transport_comp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N N' W T K K' : Over S}
  (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)
  (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S)) (u : K ⟶ N)
  (ρ' : arrowTriples N'.hom (𝟙 S) ⟶ N'.left)
  (hρ' : ρ' ≫ N'.hom = arrowTriples.hom N'.hom (𝟙 S)) (u' : K' ⟶ N')

/-- **The map to sections is natural in the generated fibration**, when the transports are. -/
theorem toSections_precomp_of_transport_comp (f : N' ⟶ N) (j : K' ⟶ K) (hf : u' ≫ f = j ≫ u)
    (hρρ : ρ' ≫ f.left = arrowTriplesMap f.left (Over.w f) (𝟙 S) ≫ ρ)
    (α' β' : T.left ⊗ K'.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
    (hjα : (T.left ◁ j.left) ≫ α = α') (hjβ : (T.left ◁ j.left) ≫ β = β')
    (hα' : α' ≫ arrowSource S = fst T.left K'.left ≫ T.hom)
    (hβ' : β' ≫ arrowSource S = snd T.left K'.left ≫ K'.hom)
    (hαβ' : β' ≫ arrowTarget S = α' ≫ arrowTarget S) :
    mapOver.postcomp T.hom (precomp f W).left (Over.w (precomp f W)) ≫
        toSections W ρ' hρ' u' α' β' hα' hβ' hαβ' =
      toSections W ρ hρ u α β hα hβ hαβ ≫
        mapOver.precomp (T.left ◁ j.left) (by rw [← hjα, Category.assoc]) W.hom := by
  have e : sectionsTriple ρ' hρ' u' α' β' hα' hβ' hαβ' ≫ endMap T.hom f.left (Over.w f) =
      (T.left ◁ j.left) ≫ sectionsTriple ρ hρ u α β hα hβ hαβ := by
    refine triples_ext ?_ ?_ ?_
    · simp only [Category.assoc, endMap_point, sectionsTriple, triplesLift_point, whiskerLeft_fst]
    · simp only [Category.assoc, endMap_arrow, sectionsTriple, triplesLift_arrow, hjα]
    · simp only [Category.assoc, endMap_end, sectionsTriple, triplesLift_end_assoc,
        triplesLift_end, movedPoint, hρρ]
      rw [← Category.assoc, ← Category.assoc (T.left ◁ j.left)]
      refine congrArg (· ≫ ρ) (triples_ext ?_ ?_ ?_)
      · simp only [Category.assoc, arrowTriplesMap, triplesLift_point, triplesLift_point_assoc,
          whiskerLeft_snd_assoc]
        exact congrArg (snd _ _ ≫ ·) (congrArg CommaMorphism.left hf)
      · simp only [← hjβ, Category.assoc, arrowTriplesMap, triplesLift_arrow]
      · simp only [← hjα, Category.assoc, arrowTriplesMap, triplesLift_end]
  rw [toSections, toSections]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (curriedMap_precomp_ends T f W)).trans ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (curriedMap T N W ≫ ·)
    ((precomp_comp _ _ _ _ _).trans ((precomp_congr e _ _).trans (precomp_comp _ _ _ _ _).symm))

end InfinityCat.mappingFibration

namespace DerivedGeometry

open InfinityCat InfinityCat.mappingFibration

/-- An edge of a nerve that is degenerate gives an isomorphism. -/
theorem isIso_homEquiv_of_eq_id {C : Type*} [Category C] {x y z : (nerve C) _⦋0⦌}
    (e : SSet.Edge x y) (h : e.edge = (SSet.Edge.id z).edge) : IsIso (nerve.homEquiv e) := by
  obtain rfl : x = z := e.src_eq.symm.trans
    ((congrArg ((nerve C).δ 1) h).trans (SSet.Edge.id z).src_eq)
  obtain rfl : y = x := e.tgt_eq.symm.trans
    ((congrArg ((nerve C).δ 0) h).trans (SSet.Edge.id x).tgt_eq)
  rw [show e = SSet.Edge.id y from SSet.Edge.ext h]
  exact (congrArg IsIso (nerve.homEquiv_id y)).mpr (IsIso.id _)

variable {k : Type u} [CommRing k] {S : SSet.{u + 1}} (π : S ⟶ nerve (CommAlgCat.{u} k))
  {N N' : Over S}

/-- A point with an edge over a constant path to a point of a Zariski open lies in it. -/
theorem IsZariskiOpen.mem_of_constant_edge {P : Set (N.left _⦋0⦌)} (hP : IsZariskiOpen π N.hom P)
    {x y : N.left _⦋0⦌} (e : SSet.Edge x y) {z : S _⦋0⦌}
    (he : N.hom.app _ e.edge = (SSet.Edge.id z).edge) (hy : y ∈ P) : x ∈ P := by
  obtain ⟨W, hW⟩ := hP x
  have hiso : IsIso (pointMap π N.hom e) := by
    refine isIso_homEquiv_of_eq_id (z := π.app _ z) _ ?_
    exact (congrArg (π.app _) he).trans (congrArg SSet.Edge.edge (SSet.Edge.map_id z π))
  refine (hW x (SSet.Edge.id x)).2 fun q _ => ?_
  have hsur : Function.Surjective (PrimeSpectrum.comap (pointMap π N.hom e).hom.toRingHom) :=
    fun q => ⟨PrimeSpectrum.comap (inv (pointMap π N.hom e)).hom.toRingHom q, by
      rw [← PrimeSpectrum.comap_comp_apply]
      refine PrimeSpectrum.ext (SetLike.ext fun a => ?_)
      change (pointMap π N.hom e ≫ inv (pointMap π N.hom e)).hom a ∈ q.asIdeal ↔ _
      rw [IsIso.hom_inv_id]
      rfl⟩
  exact (hW y e).1 hy (hsur q)

/-- The start of a homotopy over a constant path lies in a Zariski open with its end. -/
theorem IsZariskiOpen.mem_of_homotopy {P : Set (N.left _⦋0⦌)} (hP : IsZariskiOpen π N.hom P)
    {A : SSet.{u + 1}} {h : A ⟶ S} {f g : A ⟶ N.left} (K : A ⊗ Δ[1] ⟶ N.left)
    (hK₀ : SSet.ι₀ ≫ K = f) (hK₁ : SSet.ι₁ ≫ K = g) (hK : K ≫ N.hom = fst _ _ ≫ h)
    (w : A _⦋0⦌) (hw : g.app _ w ∈ P) : f.app _ w ∈ P := by
  let t : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let e : SSet.Edge (f.app _ w) (g.app _ w) :=
    .mk (K.app _ ((SSet.Edge.id w).edge, t))
      ((NatTrans.naturality_apply K (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans
        ((congrArg (K.app _) (show (A ⊗ Δ[1]).map (SimplexCategory.δ (1 : Fin 2)).op
            ((SSet.Edge.id w).edge, t) = SSet.ι₀.app (op ⦋0⦌) w from
          Prod.ext (SSet.Edge.id w).src_eq (SSet.stdSimplex.obj₀Equiv.injective rfl))).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hK₀ _) w)))
      ((NatTrans.naturality_apply K (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans
        ((congrArg (K.app _) (show (A ⊗ Δ[1]).map (SimplexCategory.δ (0 : Fin 2)).op
            ((SSet.Edge.id w).edge, t) = SSet.ι₁.app (op ⦋0⦌) w from
          Prod.ext (SSet.Edge.id w).tgt_eq (SSet.stdSimplex.obj₀Equiv.injective rfl))).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hK₁ _) w)))
  have he : N.hom.app _ e.edge = (SSet.Edge.id (h.app _ w)).edge := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋1⦌))
      (show (A ⊗ Δ[1]) _⦋1⦌ from ((SSet.Edge.id w).edge, t))).trans ?_
    exact congrArg SSet.Edge.edge (SSet.Edge.map_id w h)
  exact hP.mem_of_constant_edge π e he hw

/-- **A transport restricts to a Zariski open.** -/
theorem exists_transport_of_isZariskiOpen (i : N' ⟶ N) [Mono i.left] {P : Set (N.left _⦋0⦌)}
    (hrange : SSet.Subcomplex.range i.left = InfinityCat.fullSubcomplex _ P)
    (hP : IsZariskiOpen π N.hom P) (hN' : SSet.leftFibrations N'.hom)
    (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
    (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S))
    (hρc : constTriple N.hom (𝟙 S) ≫ ρ = pullback.fst N.hom (𝟙 S)) :
    ∃ ρ' : arrowTriples N'.hom (𝟙 S) ⟶ N'.left,
      ρ' ≫ N'.hom = arrowTriples.hom N'.hom (𝟙 S) ∧
        constTriple N'.hom (𝟙 S) ≫ ρ' = pullback.fst N'.hom (𝟙 S) ∧
          ρ' ≫ i.left = arrowTriplesMap i.left (Over.w i) (𝟙 S) ≫ ρ := by
  let M := arrowTriplesMap i.left (Over.w i) (𝟙 S) ≫ ρ
  have hM : M ≫ N.hom = arrowTriples.hom N'.hom (𝟙 S) := by
    rw [Category.assoc, hρ, arrowTriplesMap_hom]
  obtain ⟨ρ₀, -, hρ₀⟩ := exists_transport (S := S) hN'
  have hMc : constTriple N'.hom (𝟙 S) ≫ M = pullback.fst N'.hom (𝟙 S) ≫ i.left := by
    rw [← reassoc_of% hρ₀, constTriple_transport_comp ρ ρ₀ i hρc hρ₀]
  obtain ⟨r, H, -, -, h₀, h₁, hH⟩ := exists_deformation N'.hom (𝟙 S) hN'
  let K := H ≫ M
  have hK : K ≫ N.hom = fst _ _ ≫ arrowTriples.hom N'.hom (𝟙 S) := by
    rw [Category.assoc, hM, hH]
  have hK₀ : SSet.ι₀ ≫ K = M := by rw [reassoc_of% h₀]
  have hK₁ : SSet.ι₁ ≫ K = (r ≫ pullback.fst _ _) ≫ i.left := by
    rw [reassoc_of% h₁, hMc, Category.assoc]
  have hmem : ∀ w, M.app (op ⦋0⦌) w ∈ P := fun w => by
    refine hP.mem_of_homotopy π K hK₀ hK₁ hK w ?_
    have h : i.left.app (op ⦋0⦌) ((r ≫ pullback.fst _ _).app (op ⦋0⦌) w) ∈
        (SSet.Subcomplex.range i.left).obj (op ⦋0⦌) := ⟨_, rfl⟩
    rw [hrange] at h
    simpa using h (𝟙 _)
  have hr : SSet.Subcomplex.range M ≤ SSet.Subcomplex.range i.left := by
    rw [hrange]
    rintro n _ ⟨z, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact hmem _
  let l := SSet.Subcomplex.lift M hr ≫ inv (SSet.Subcomplex.toRange i.left)
  have hl : l ≫ i.left = M := by
    rw [Category.assoc, show inv (SSet.Subcomplex.toRange i.left) ≫ i.left = _ from
      (IsIso.inv_comp_eq _).2 (SSet.Subcomplex.toRange_ι i.left).symm, SSet.Subcomplex.lift_ι]
  refine ⟨l, ?_, (cancel_mono i.left).1 ?_, hl⟩
  · exact (congrArg (l ≫ ·) (Over.w i).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ N.hom) hl).trans hM))
  · rw [Category.assoc, hl, hMc]

end DerivedGeometry

end
