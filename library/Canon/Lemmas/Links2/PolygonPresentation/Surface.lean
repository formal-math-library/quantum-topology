/-
A space with a polygonal presentation is a closed surface.
-/
import Canon.Lemmas.Links2.PolygonPresentation.Separation
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Spaces with a polygonal presentation are closed surfaces

The corners that become one vertex follow each other in a cycle, so that the sectors of the polygons
at them fit together to a disc.  This is known for the presentations in the lemma library on
polygons in surfaces, and every polygonal presentation is one of them.

## Main definition

* `Published2.PolygonPresentation.toSurface`: the same presentation in the form of this library.

## Main results

* `Published2.PolygonPresentation.isClosedManifold`: the space is a closed surface.
* `Published2.PolygonPresentation.eulerNumber_eq_eulerCharacteristic`: the Euler number is the Euler
  characteristic of the space.
* `Published2.isNonseparating_of_isClosedManifold`: no point of a closed surface separates its small
  neighbourhoods.
-/

open Metric NormalSurfaces Set Topology unitInterval
open Surface (rim turnParam)

namespace Published2.PolygonPresentation

/-- Parameters of a side kept or reversed, in two ways of writing. -/
theorem turnParam_eq_cond (b : Bool) (t : I) : turnParam b t = (cond (!b) t (σ t) : I) := by
  cases b <;> rfl

section Discs

variable {X : Type*} [TopologicalSpace X] (Q : PolygonPresentation X)

open scoped Classical in
/-- The map of one polygon, defined on the whole plane; outside the disc its value is that at the
centre. -/
noncomputable def discMap (f : Q.Face) (z : ℂ) : X :=
  if h : z ∈ closedBall (0 : ℂ) 1 then Q.map ⟨f, z, h⟩ else Q.map ⟨f, 0, by simp⟩

/-- On the polygon it is the map of the presentation. -/
theorem discMap_coe (a : Σ _ : Q.Face, closedBall (0 : ℂ) 1) : Q.discMap a.1 a.2 = Q.map a :=
  dif_pos a.2.2

/-- The same presentation, in the form of the lemma library on polygons in surfaces: the polygons
are mapped one by one, and their maps are defined on the whole plane. -/
noncomputable def toSurface : Surface.PolygonPresentation X Q.Face where
  sides := Q.numSides
  two_le := Q.two_le_numSides
  map := Q.discMap
  continuousOn f := continuousOn_iff_continuous_domRestrict.2
    ((Q.isQuotientMap_map.continuous.comp (continuous_polygon f)).congr fun z =>
      (Q.discMap_coe ⟨f, z⟩).symm)
  partner := Q.pair
  partner_partner := Q.pair_pair
  partner_ne := Q.pair_ne
  flipped s := !Q.isParallel s
  glue s t ht := by
    lift t to I using ht
    rw [turnParam_eq_cond, Bool.not_not]
    exact (Q.discMap_coe (sidePoint s t)).trans ((Q.map_pair s t).symm.trans
      (Q.discMap_coe (sidePoint (Q.pair s) _)).symm)
  cover x := by
    obtain ⟨⟨f, z⟩, rfl⟩ := Q.isQuotientMap_map.surjective x
    exact ⟨f, z, z.2, Q.discMap_coe ⟨f, z⟩⟩
  interior_inj i z hz j w hw h := by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have h' : Q.map ⟨i, z, ball_subset_closedBall hz⟩ = Q.map ⟨j, w, hw⟩ :=
      (Q.discMap_coe ⟨i, z, _⟩).symm.trans (h.symm.trans (Q.discMap_coe ⟨j, w, hw⟩))
    rcases Q.eq_or_of_map_eq _ _ h' with h | ⟨s, t, h, -⟩ | ⟨s, -, h, -⟩
    · obtain ⟨rfl, h₂⟩ := Sigma.mk.inj h
      exact ⟨rfl, (congrArg Subtype.val (eq_of_heq h₂)).symm⟩
    · exact absurd ((congrArg (fun a : Σ _ : Q.Face, closedBall (0 : ℂ) 1 => ‖(a.2 : ℂ)‖) h).trans
        (norm_sidePoint s t)) hz'.ne
    · exact absurd ((congrArg (fun a : Σ _ : Q.Face, closedBall (0 : ℂ) 1 => ‖(a.2 : ℂ)‖) h).trans
        (norm_sidePoint s 0)) hz'.ne
  side_inj s t ht j w hw h := by
    lift t to I using Ioo_subset_Icc_self ht
    have h' : Q.map (sidePoint s t) = Q.map ⟨j, ⟨w, hw⟩⟩ :=
      (Q.discMap_coe (sidePoint s t)).symm.trans (h.symm.trans (Q.discMap_coe ⟨j, w, hw⟩))
    have ht₀ : t ≠ 0 := unitInterval.pos_iff_ne_zero.1 ht.1
    have ht₁ : t ≠ 1 := unitInterval.lt_one_iff_ne_one.1 ht.2
    rcases Q.eq_or_of_map_eq _ _ h' with h | ⟨s', t', h₁, h₂⟩ | ⟨s', -, h, -⟩
    · exact Or.inl ⟨congrArg Sigma.fst h.symm,
        congrArg (fun a : Σ _ : Q.Face, closedBall (0 : ℂ) 1 => (a.2 : ℂ)) h.symm⟩
    · obtain ⟨rfl, rfl⟩ := eq_of_sidePoint_eq ht₀ ht₁ h₁
      refine Or.inr ⟨congrArg Sigma.fst h₂, ?_⟩
      rw [turnParam_eq_cond, Bool.not_not]
      exact congrArg (fun a : Σ _ : Q.Face, closedBall (0 : ℂ) 1 => (a.2 : ℂ)) h₂
    · exact ((eq_zero_or_one_of_eq_corner h).elim ht₀ ht₁).elim

end Discs

/-- The corner at an end of a side. -/
noncomputable def endCorner {F : Type} {n : F → ℕ} (e : (Σ f, Fin (n f)) × Bool) :
    Σ _ : F, closedBall (0 : ℂ) 1 :=
  sidePoint e.1 (cond e.2 1 0)

section Joined

variable {X : Type} [TopologicalSpace X] (Q : PolygonPresentation X)

/-- The image of an end of a side. -/
theorem endPoint_toSurface (e : Q.toSurface.Side × Bool) :
    endPoint Q.toSurface e 0 = Q.map (endCorner (n := Q.numSides) e) := by
  rw [endPoint, ← Q.discMap_coe]
  obtain ⟨s, _ | _⟩ := e
  · rfl
  · simp only [turnParam, if_true, sub_zero]
    rfl

/-- Ends at the same corner of a polygon are equal or the two ends there. -/
theorem eq_or_eq_cornerSwap_of_endCorner [Fintype Q.Face] {e e' : Q.toSurface.Side × Bool}
    (h : endCorner (n := Q.numSides) e' = endCorner (n := Q.numSides) e) :
    e' = e ∨ e' = cornerSwap Q.toSurface e := by
  have hi : e'.1.1 = e.1.1 := congrArg (fun a : Σ _ : Q.Face, closedBall (0 : ℂ) 1 => a.1) h
  refine eq_or_eq_cornerSwap hi ?_
  have h' := congrArg (fun a : Σ _ : Q.Face, closedBall (0 : ℂ) 1 => (a.2 : ℂ)) h
  have key : ∀ e : Q.toSurface.Side × Bool,
      endCentre Q.toSurface e = (endCorner (n := Q.numSides) e).2 := by
    rintro ⟨s, _ | _⟩
    · rfl
    · simp only [endCentre, turnParam, if_true, sub_zero]
      rfl
  rw [key, key]
  exact h'

/-- The ends of sides at a vertex are joined by corners and glued sides. -/
theorem joinedCorners_toSurface [Fintype Q.Face] : JoinedCorners Q.toSurface univ := by
  let corner : Q.toSurface.Side × Bool → Σ _ : Q.Face, closedBall (0 : ℂ) 1 :=
    endCorner (n := Q.numSides)
  let R : Q.toSurface.Side × Bool → Q.toSurface.Side × Bool → Prop :=
    fun c d => d = cornerSwap Q.toSurface c ∨ d = glueEnd Q.toSurface univ c
  have hR : Std.Symm R := ⟨by
    rintro c d (rfl | rfl)
    · exact Or.inl (cornerSwap_cornerSwap c).symm
    · exact Or.inr (glueEnd_glueEnd (mem_univ _)).symm⟩
  have hsame : ∀ {c d}, corner d = corner c → Relation.ReflTransGen R c d := fun h =>
    (Q.eq_or_eq_cornerSwap_of_endCorner h).elim (fun h => h ▸ .refl) fun h => .single (Or.inl h)
  have hcorner : ∀ (q : Σ f, Fin (Q.numSides f)) (r : I),
      (∃ c, corner c = sidePoint q r) ↔ r = 0 ∨ r = 1 := by
    refine fun q r => ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      obtain ⟨q', hq'⟩ := exists_eq_corner (n := Q.numSides) c.1 (t := cond c.2 1 0)
        (by cases c.2 <;> simp)
      exact eq_zero_or_one_of_eq_corner (hc.symm.trans hq')
    · rintro (rfl | rfl)
      · exact ⟨(q, false), rfl⟩
      · exact ⟨(q, true), rfl⟩
  -- an end, and the end of the partner side to which it is glued
  have hglue (s : Σ f, Fin (Q.numSides f)) (c : Bool) :
      corner (glueEnd Q.toSurface univ (s, c)) =
        sidePoint (Q.pair s) (cond (Q.isParallel s) (cond c 1 0) (σ (cond c 1 0))) := by
    rw [glueEnd_of_mem (mem_univ _)]
    show sidePoint (Q.pair s) (cond (xor c (!Q.isParallel s)) 1 0) = _
    cases c <;> cases Q.isParallel s <;> simp
  have key : ∀ x y, Relation.EqvGen (Glued Q.pair Q.isParallel) x y →
      ((∃ c, corner c = x) ↔ ∃ d, corner d = y) ∧
        ∀ c d, corner c = x → corner d = y → Relation.ReflTransGen R c d := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨s, t, rfl, rfl⟩ := h
      refine ⟨(hcorner _ _).trans ((cond_symm_eq_iff _ t).symm.trans (hcorner _ _).symm),
        fun c d hc hd => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a : Bool, cond a 1 0 = t := by
        rcases (hcorner s t).1 ⟨c, hc⟩ with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      exact ((hsame (d := (s, a)) hc.symm).tail (Or.inr rfl)).trans
        (hsame (hd.trans (hglue s a).symm))
    | refl x => exact ⟨Iff.rfl, fun c d hc hd => hsame (hd.trans hc.symm)⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun c d hc hd =>
        (Relation.ReflTransGen.stdSymm (r := R)).symm _ _ (ih.2 d c hd hc)⟩
    | trans x y z _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun c d hc hd => ?_⟩
      obtain ⟨m, hm⟩ := ih.1.1 ⟨c, hc⟩
      exact (ih.2 c m hc hm).trans (ih'.2 m d hm hd)
  intro e e' _ _ h
  rw [endPoint_toSurface, endPoint_toSurface] at h
  exact (key _ _ ((Q.map_eq_map_iff _ _).1 h)).2 e e' rfl rfl

include Q in
/-- Every point has a chart to the plane. -/
theorem exists_planeChart (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ Φ.source := by
  have := Q.finite_face
  have := Fintype.ofFinite Q.Face
  have := Q.t2Space
  have h (x : X) : x ∈ carrier Q.toSurface univ := by
    obtain ⟨f, z, hz, hx⟩ := Q.toSurface.cover x
    exact ⟨f, mem_univ f, z, hz, hx⟩
  obtain ⟨e, he⟩ := exists_planeChart_univ Q.joinedCorners_toSurface ⟨x, h x⟩
  let j : X ≃ₜ carrier Q.toSurface univ :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr (eq_univ_of_forall h).symm)
  refine ⟨j.toOpenPartialHomeomorph.trans (e.symm.trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph), ?_⟩
  simpa [show j x = ⟨x, h x⟩ from rfl] using he

/-- The Euler number is the Euler characteristic of the space. -/
theorem eulerNumber_eq_eulerCharacteristic :
    Q.eulerNumber = AlgebraicTopology.eulerCharacteristic X := by
  have := Q.finite_face
  have := Fintype.ofFinite Q.Face
  have := Q.t2Space
  have h := two_mul_eulerCharacteristic_carrier (P := Q.toSurface) univ
  have hX : carrier Q.toSurface univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨f, z, hz, hx⟩ := Q.toSurface.cover x
    exact ⟨f, mem_univ f, z, hz, hx⟩
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    ((Homeomorph.setCongr hX).trans (Homeomorph.Set.univ X))] at h
  have h1 : cornerSet Q.toSurface univ =
      range fun s : Σ f, Fin (Q.numSides f) => Q.map (sidePoint s 0) := by
    ext x
    simp only [cornerSet, mem_univ, true_and]
    exact exists_congr fun s => Eq.congr_left (Q.discMap_coe (sidePoint (n := Q.numSides) s 0))
  have h2 : {s : Q.toSurface.Side | s.1 ∈ univ}.ncard = Nat.card (Σ f, Fin (Q.numSides f)) := by
    simp only [mem_univ, ofPred_true, ncard_univ]
    rfl
  have h3 : {s : Q.toSurface.Side | s.1 ∈ univ ∧ (Q.toSurface.partner s).1 ∉ univ}.ncard = 0 := by
    simp
  rw [h1, h2, h3, ncard_univ] at h
  rw [eulerNumber]
  omega

end Joined

section Quotient

variable {X : Type*} [TopologicalSpace X] (Q : PolygonPresentation X)

/-- The presentation of the quotient of the polygons by the gluing of their sides. -/
def quotient : PolygonPresentation (Quot (Glued Q.pair Q.isParallel)) where
  __ := Q
  map := Quot.mk _
  isQuotientMap_map := isQuotientMap_quot_mk
  map_eq_map_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The space is the quotient of the polygons by the gluing of their sides. -/
noncomputable def homeomorph : Quot (Glued Q.pair Q.isParallel) ≃ₜ X :=
  isQuotientMap_quot_mk.homeomorphOfKerEq Q.isQuotientMap_map fun x y =>
    (Q.quotient.map_eq_map_iff x y).trans (Q.map_eq_map_iff x y).symm

include Q in
/-- A space with a polygonal presentation is a closed surface. -/
theorem isClosedManifold : TopManifold.IsClosedManifold 2 X := by
  have := Q.quotient.compactSpace
  have := Q.quotient.t2Space
  exact (TopManifold.isClosedManifold_of_compactSpace Q.quotient.exists_planeChart).of_homeomorph
    Q.homeomorph

end Quotient

end Published2.PolygonPresentation

/-- No point of a closed surface separates its small neighbourhoods. -/
theorem Published2.isNonseparating_of_isClosedManifold {X : Type*} [TopologicalSpace X]
    (h : TopManifold.IsClosedManifold 2 X) (x : X) : IsNonseparating x := by
  let : ChartedSpace ℂ X :=
    { atlas := univ
      chartAt := fun x => (h.exists_chart x).choose.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph
      mem_chart_source := fun x => by simpa using (h.exists_chart x).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  refine .of_isPreconnected fun N hN => ?_
  obtain ⟨S, hSN, hS, hxS⟩ := mem_nhds_iff.1 hN
  obtain ⟨U, hU, hxU, hUS, hpre, -⟩ := SurfaceHomogeneous.exists_nhd_diff_singleton hS hxS
  exact ⟨U, hUS.trans hSN, hU.mem_nhds hxU, hpre⟩
