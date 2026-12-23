/-
The values of the quantum trace on the vertical arcs of a triangle, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Lemmas.Links2.Proofs.StatedTangle.SurfaceClass
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalArc
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Basic
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryCircles
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideOrder
import Canon.Other.Proofs.Lemmas.Skein.Stated.BoundarySideOrder
import Canon.Published2.QuantumTrace.Properties

/-!
# The values of the quantum trace on vertical arcs

Bonahon and Wong prescribe the quantum trace of an ideal triangle on vertical arcs: on those that
turn around a corner and on those that return to their side. In the proofs the arcs are framed
curves over a marked surface with an ideal triangulation, and officially they are bands over the
surface without its marked points, triangulated by glued ideal triangles. For every triangulated
marked surface and every function on isotopy classes of stated tangles the two conditions agree.

## Main definitions

* `Published2.Links.QuantumTrace.torusEquiv`: the Chekhov–Fock algebras of the two triangulations.

## Main results

* `Published2.Links.QuantumTrace.boundaryPrecedes_iff_lt`: the order along a boundary side.
* `Published2.Links.QuantumTrace.hasCornerValues_iff`: the values on the arcs around corners.
* `Published2.Links.QuantumTrace.hasTriangleValues_iff`: the values on all vertical arcs.
-/

noncomputable section

open Set Canon Skein.MarkedBridge
open Published2.Links.StatedTangle Published2.Links.IdealTriangulation
open Published2.Links.TriangleGluing
open scoped Manifold

namespace Published2.Links.QuantumTrace

variable {S : Canon.MarkedSurface} (T : Canon.IdealTriangulation S)

/-! ### The order along a boundary side -/

/-- The points of a boundary side follow each other along the boundary as their parameters do. -/
theorem boundaryPrecedes_iff_lt {f : Fin T.numFaces} {k : Fin 3}
    (hb : (T.edge (T.side f k)).IsBoundary) {s t : ℝ} {x y : S.punctured}
    (hx : (toOfficial T).IsSidePoint f k s x) (hy : (toOfficial T).IsSidePoint f k t y) :
    S.BoundaryPrecedes x y ↔ s < t := by
  obtain ⟨h, hc, hB, hI, hS, hf⟩ := exists_faceMap_toOfficial T f
  have key : ∀ {s x}, (toOfficial T).IsSidePoint f k s x → s ∈ Ioo (0 : ℝ) 1 ∧
      ∃ s' ∈ Ioo (0 : ℝ) 1, h (Canon.sidePath k s) = Canon.sidePath k s' ∧
        (x : S.carrier) = T.face f (Canon.sidePath k s') := fun {s x} hx => by
    have hs : s ∈ Ioo (0 : ℝ) 1 := hx.pos_lt_one
    obtain ⟨s', hs', e⟩ := (Canon.sidePath_image k).superset
      ((hS k).mapsTo (Canon.sidePath_image k ▸ mem_image_of_mem _ hs))
    refine ⟨hs, s', hs', e.symm, ?_⟩
    rw [hx.eq ((toOfficial T).isSidePoint_faceMap_sideAt f k hs.1 hs.2), hf, planePoint_sideAt, e]
  have hlt : ∀ {s t x y}, (toOfficial T).IsSidePoint f k s x → (toOfficial T).IsSidePoint f k t y →
      s < t → S.BoundaryPrecedes x y := fun {s t x y} hx hy hst => by
    obtain ⟨hs, s', hs', es, ex⟩ := key hx
    obtain ⟨ht, t', ht', et, ey⟩ := key hy
    rw [ex, ey]
    exact T.boundaryPrecedes_sidePath hb hs' ht' (Canon.lt_of_mapsTo_sides (d := 0)
      (hc.mono sdiff_subset) (hB.injOn.mono sdiff_subset) hI.mapsTo
      (fun k => by simpa using (hS k).mapsTo) hs ht hs' ht' (by simpa using es) (by simpa using et)
      hst)
  obtain ⟨hs, s', hs', -, ex⟩ := key hx
  have hm := T.exists_marked_mem_boundary (x := x) (hb (by
    rw [ex]
    exact (T.face_side f k).mapsTo (Canon.sidePath_image k ▸ mem_image_of_mem _ hs')))
  refine ⟨fun h => ?_, hlt hx hy⟩
  rcases lt_trichotomy s t with e | rfl | e
  · exact e
  · exact absurd (hx.eq hy ▸ h) (MarkedSurface.not_boundaryPrecedes_self hm)
  · exact absurd (hlt hy hx e) (MarkedSurface.not_boundaryPrecedes_symm hm h)

/-! ### The Chekhov–Fock algebras -/

variable {R : Type*} [CommRing R] (w : Rˣ)

/-- The Chekhov–Fock algebra which the proofs attach to an ideal triangulation of a marked surface
is the official one of the triangulation of the surface without its marked points. -/
def torusEquiv : T.gluing.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w (toOfficial T).side :=
  (toOfficial_side T).symm.rec (motive := fun s _ =>
    T.gluing.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w s) (chekhovFockEquiv T.gluing w)

/-- Monomials with the same exponent correspond to each other. -/
theorem torusEquiv_monomial (k : Fin T.numEdges → ℤ) :
    torusEquiv T w (Canon.BasedQuantumTorus.monomial w T.gluing.skewAdjacency k) =
      Skein.ChekhovFock.monomial w (toOfficial T).side k := by
  have h : ∀ (s : Fin T.numFaces → Fin 3 → Fin T.numEdges) (e : T.gluing.side = s),
      (e.rec (motive := fun s _ => T.gluing.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w s)
        (chekhovFockEquiv T.gluing w)) (Canon.BasedQuantumTorus.monomial w _ k) =
      Skein.ChekhovFock.monomial w s k := by
    rintro _ rfl
    exact chekhovFockEquiv_monomial T.gluing w k
  exact h _ (toOfficial_side T).symm

/-- The values on the arcs around a corner correspond to each other. -/
theorem torusEquiv_cornerValue (φ : Fin T.numFaces) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    torusEquiv T w (if ε₁ = -1 ∧ ε₂ = 1 then 0
      else Canon.BasedQuantumTorus.monomial w T.gluing.skewAdjacency
        (Pi.single (T.gluing.side φ (k + 1)) (ε₁ : ℤ) + Pi.single (T.gluing.side φ k) (ε₂ : ℤ))) =
      Skein.IsQuantumTrace.cornerValue w (toOfficial T).side φ k ε₁ ε₂ := by
  unfold Skein.IsQuantumTrace.cornerValue
  split_ifs
  · exact map_zero _
  · rw [torusEquiv_monomial, toOfficial_side]
    congr!

/-- The values on the arcs that return to their side correspond to each other. -/
theorem torusEquiv_returnValue (ε₁ ε₂ : ℤˣ) :
    torusEquiv T w (if ε₁ = ε₂ then 0
      else if ε₁ = 1 then (-((w ^ (-5 : ℤ) : Rˣ) : R)) • 1 else ((w⁻¹ : Rˣ) : R) • 1) =
      algebraMap R _ (Skein.IsQuantumTrace.returnValue w ε₁ ε₂) := by
  unfold Skein.IsQuantumTrace.returnValue
  split_ifs
  · simp
  · rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one, zpow_neg, inv_pow]
    rfl
  · rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]

/-! ### Functions on stated tangles -/

variable {T w}

/-- The two triangulations have the same points on the edge of a side. -/
theorem mem_edgeSet_iff {x : S.punctured} {φ : Fin T.numFaces} {k : Fin 3} :
    x ∈ (toOfficial T).edgeSet ((toOfficial T).side φ k) ↔
      (x : S.carrier) ∈ (T.edge (T.side φ k)).inner := by
  rw [← image_edgeSet_toOfficial, toOfficial_side, Subtype.val_injective.mem_set_image]

/-- Every point of an edge has a parameter on each side that lies on the edge. -/
theorem exists_isSidePoint {x : S.punctured} {φ : Fin T.numFaces} {k : Fin 3}
    (hx : (x : S.carrier) ∈ (T.edge (T.side φ k)).inner) :
    ∃ s, (toOfficial T).IsSidePoint φ k s x := by
  obtain ⟨φ', k', s, e, hs⟩ :=
    Surface.IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 (mem_edgeSet_iff.2 hx)
  by_cases h : ((φ', k') : Fin T.numFaces × Fin 3) = (φ, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨s, hs⟩
  · exact ⟨_, hs.opposite h e⟩

variable {f : Canon.Skein.StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra w}
  {t : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured → Skein.ChekhovFock R w (toOfficial T).side}

/-- Values on vertical arcs that depend on the states and on the position of the ends are prescribed
for the framed arcs of the proofs exactly if they are for the official bands. -/
theorem forall_isVerticalArc_iff (h : ∀ α K, Represents α K → t K = torusEquiv T w (f α))
    {C : S.punctured × ℝ → S.punctured × ℝ → Prop}
    (hC : ∀ p q, C (squashMap p) (squashMap q) ↔ C p q)
    (v : ℤˣ → ℤˣ → T.gluing.ChekhovFockAlgebra w) :
    (∀ (α : Canon.Skein.StatedTangle S.punctured) (p q : α.End), α.IsVerticalArc → p ≠ q →
      C (α.endPoint p).proj (α.endPoint q).proj → f α = v (α.state p) (α.state q)) ↔
    ∀ (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured) (p₁ p₂ : S.punctured × ℝ) (ε₁ ε₂ : ℤˣ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ → C p₁ p₂ → t K = torusEquiv T w (v ε₁ ε₂) := by
  constructor
  · intro H K p₁ p₂ ε₁ ε₂ hK hp
    obtain ⟨α, i, hα, hαK, h1, h2, rfl, rfl⟩ := exists_represents_isVerticalArc hK
    rw [h α K hαK, H α (i, false) (i, true) hα (by simp)]
    show C (α.arc i 0).proj (α.arc i 1).proj
    rwa [h1, h2, hC]
  · rintro H α ⟨i, b⟩ ⟨j, c⟩ hα hpq hp
    have : Subsingleton (Fin α.numArcs) := Fin.subsingleton_iff_le_one.2 hα.2.1.le
    obtain rfl := Subsingleton.elim i j
    obtain ⟨K, hαK, hK⟩ := exists_isBandsOf_isVerticalArc hα i
    refine (torusEquiv T w).injective ((h α K hαK.represents).symm.trans ?_)
    cases b <;> cases c
    · exact absurd rfl hpq
    · exact H K _ _ _ _ hK hp
    · exact H K _ _ _ _ hK.symm hp
    · exact absurd rfl hpq

/-- **The values on corner arcs.** Let `f` and `t` be functions on stated tangles, `f` on the framed
curves of the proofs and `t` on official stated tangles, which take the same values on tangles that
represent each other. For every triangulated marked surface `f` has the corner values of the proofs
exactly if `t` has the official corner values on every face. -/
theorem hasCornerValues_iff (h : ∀ α K, Represents α K → t K = torusEquiv T w (f α)) :
    T.HasCornerValues w f ↔
      ∀ φ, Published2.QuantumTrace.HasCornerValues w (toOfficial T) φ t := by
  have key := fun φ k => forall_isVerticalArc_iff h (C := fun p q =>
    (p.1 : S.carrier) ∈ (T.edge (T.side φ (k + 1))).inner ∧
      (q.1 : S.carrier) ∈ (T.edge (T.side φ k)).inner) (fun _ _ => Iff.rfl)
    fun ε₁ ε₂ => if ε₁ = -1 ∧ ε₂ = 1 then 0
      else Canon.BasedQuantumTorus.monomial w T.gluing.skewAdjacency
        (Pi.single (T.gluing.side φ (k + 1)) (ε₁ : ℤ) + Pi.single (T.gluing.side φ k) (ε₂ : ℤ))
  constructor
  · intro H φ K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
    rw [← torusEquiv_cornerValue]
    exact (key φ k).1 (fun α p q hα hpq hC => H α p q hα hpq φ k hC.1 hC.2) K p₁ p₂ ε₁ ε₂ hK
      ⟨mem_edgeSet_iff.1 h₁, mem_edgeSet_iff.1 h₂⟩
  · intro H α p q hα hpq φ k h₁ h₂
    exact (key φ k).2 (fun K p₁ p₂ ε₁ ε₂ hK hC => (H φ K p₁ p₂ ε₁ ε₂ k hK (mem_edgeSet_iff.2 hC.1)
      (mem_edgeSet_iff.2 hC.2)).trans (torusEquiv_cornerValue T w φ k ε₁ ε₂).symm) α p q hα hpq
        ⟨h₁, h₂⟩

/-- **The values on vertical arcs.** Let `f` and `t` be functions on stated tangles, `f` on the
framed curves of the proofs and `t` on official stated tangles, which take the same values on
tangles that represent each other. For every triangulated marked surface `f` has the values of
Bonahon and Wong on vertical arcs in the sense of the proofs exactly if `t` has the official values
on every face. -/
theorem hasTriangleValues_iff (h : ∀ α K, Represents α K → t K = torusEquiv T w (f α)) :
    T.HasTriangleValues w f ↔
      ∀ φ, Published2.QuantumTrace.HasTriangleValues w (toOfficial T) φ t := by
  have key := forall_isVerticalArc_iff h (C := fun p q => ∃ φ k s₁ s₂,
    (toOfficial T).IsSidePoint φ k s₁ p.1 ∧ (toOfficial T).IsSidePoint φ k s₂ q.1 ∧ s₁ < s₂ ∧
      q.2 < p.2) (fun p q => by simp [squashMap, Real.sigmoid_strictMono.lt_iff_lt])
    fun ε₁ ε₂ => if ε₁ = ε₂ then 0
      else if ε₁ = 1 then (-((w ^ (-5 : ℤ) : Rˣ) : R)) • 1 else ((w⁻¹ : Rˣ) : R) • 1
  have hb : ∀ (α : Canon.Skein.StatedTangle S.punctured) (p : α.End) φ k,
      T.EndOnEdge α.toTangle p (T.side φ k) → (T.edge (T.side φ k)).IsBoundary :=
    fun α p φ k hp => (T.edge _).isInterior_or_isBoundary.resolve_left fun hi =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hi hp)
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary p.1 p.2))
  constructor
  · rintro ⟨H₁, H₂⟩ φ
    refine ⟨(hasCornerValues_iff h).1 H₁ φ, fun K p₁ p₂ ε₁ ε₂ k s₁ s₂ hK h₁ h₂ hs hh => ?_⟩
    rw [← torusEquiv_returnValue]
    refine key.1 ?_ K p₁ p₂ ε₁ ε₂ hK ⟨φ, k, s₁, s₂, h₁, h₂, hs, hh⟩
    rintro α p q hα hpq ⟨φ, k, s₁, s₂, h₁, h₂, hs, hh⟩
    have hp : T.EndOnEdge α.toTangle p (T.side φ k) := mem_edgeSet_iff.1 h₁.mem_edgeSet
    exact H₂ α p q hα hpq _ hp (mem_edgeSet_iff.1 h₂.mem_edgeSet) hh
      ((boundaryPrecedes_iff_lt T (hb α p φ k hp) h₁ h₂).2 hs)
  · refine fun H => ⟨(hasCornerValues_iff h).2 fun φ => (H φ).1,
      fun α p q hα hpq i hp hq hh hpr => key.2 ?_ α p q hα hpq ?_⟩
    · rintro K p₁ p₂ ε₁ ε₂ hK ⟨φ, k, s₁, s₂, h₁, h₂, hs, hh⟩
      exact ((H φ).2 K p₁ p₂ ε₁ ε₂ k s₁ s₂ hK h₁ h₂ hs hh).trans
        (torusEquiv_returnValue T w ε₁ ε₂).symm
    · obtain ⟨⟨φ, k⟩, rfl⟩ := T.exists_side_eq i
      obtain ⟨s₁, h₁⟩ := exists_isSidePoint hp
      obtain ⟨s₂, h₂⟩ := exists_isSidePoint hq
      exact ⟨φ, k, s₁, s₂, h₁, h₂, (boundaryPrecedes_iff_lt T (hb α p φ k hp) h₁ h₂).1 hpr, hh⟩

end Published2.Links.QuantumTrace
