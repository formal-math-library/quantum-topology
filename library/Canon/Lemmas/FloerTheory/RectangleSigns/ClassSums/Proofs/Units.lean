/-
Lemmas only: the values of the configurations over a class are units.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Translate.OrientedIso
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEndsAssembly
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Values
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Rigid
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.Plumbing
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedVertices
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedIndex

/-!
# The values of the configurations are units

In a regular plumbed family a rigid rectangle up to the truncation is regular in the frames where
its height is above a fifth, so an orientation of that frame gives it the sign one or minus one.
A selected disc of a good path and a triangle of a regular family have such signs too.  Hence the
values of the class sums are units on the configurations over a class up to the truncation
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.isUnit_diskSign`, `FloerTheory.RectangleSigns.isUnit_triangleSign`:
  the discs and triangles.
* `FloerTheory.RectangleSigns.isUnit_cornerValue`: the rectangles.
* `FloerTheory.RectangleSigns.isUnit_configurationSign_cornerValue`: the configurations over a class.
-/

open Set Metric HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {J : Fin N → Fin N → D.PathOn}
  (hgood : ∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b))

include hgood in
/-- **A disc of index one of a good path has a unit sign.** -/
theorem isUnit_diskSign {a b : Fin N} (hab : a < b)
    (os : CoherentOrientation {Q | (Δ.pairData a b hab.ne).IsPath Q}
      (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
    {x y : D.Generator a b} (t : Degeneration.Disc (D.curve a) (D.curve b) (J a b) x y) :
    IsUnit (os.diskSign (x := x) (y := y) (J a b) t.1.1 t.2.1) :=
  Int.isUnit_iff.2 (FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc (Δ.pairData a b hab.ne)
    (p := 4) (by norm_num) (by norm_num) (fun _ h => h) os (hgood a b hab).path t.1.2
    (fun u hu => by
      obtain ⟨-, hW, -, hhol⟩ := id hu
      exact (hgood a b hab).regular (hgood a b hab).path x y u ⟨hW, hhol⟩
        (D.exists_ne_of_index_one hab.ne t.1.2 hu)) t.2.2)

/-- **A triangle of index zero of a regular family has a unit sign.** -/
theorem isUnit_triangleSign
    (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 4 a b h.ne (J a b))
    {a b c : Fin N} (hab : a < b) (hbc : b < c) {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 4 J a b c K)
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve b)) (torus (range ∘ D.curve c))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve a)) (torus (range ∘ D.curve c))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set (D.Generator a b)}
    (o : TriangleOrientation oab obc oac (J a b) (J b c) (J a c) 𝒦 G) (hK𝒦 : K ∈ 𝒦)
    {x : D.Generator a b} {y : D.Generator b c} {v : D.Generator a c}
    (t : Weighted.Triangle (D.curve a) (D.curve b) (D.curve c) K x y v) :
    IsUnit (o.triangleSign (x := x) (y := y) (v := v) K t.1.1 t.2.1) :=
  Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o
    (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hab.ne hbc.ne (hab.trans hbc).ne
      (by norm_num) (by norm_num) (hpath a b hab) (hpath b c hbc) (hpath a c (hab.trans hbc)) hK o
      hK𝒦 t.1.2 t.2.2))

variable {i j l o : Fin N} (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {β : ℕ} {ς : ℝ → ℝ} {T a₀ b₀ : ℝ} {Jr : RectangleFields D.Surface D.d}
  (hPl : IsRegularPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ β ς T a₀ b₀ Jr)
  {o₀ o₁ o₂ o₃ : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o →
    RectangleSignFunction D.Surface D.d}
  (ho₀ : ∀ x y z v (R : D.RectClass x y z v),
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
    (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
    IsRectangleOrientation (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      {q ∈ rectangleModuli Jr R | 1 / 5 < q.1} (o₀ x y z v))
  (ho₁ : ∀ x y z v (R : D.RectClass x y z v),
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
    (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
    IsRectangleOrientation (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      {q ∈ rectangleModuli (turnedFamily Jr) (turnClass R) | 1 / 5 < q.1} (o₁ x y z v))
  (ho₂ : ∀ x y z v (R : D.RectClass x y z v),
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
    (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
    IsRectangleOrientation (D.curve l) (D.curve o) (D.curve i) (D.curve j)
      (turnedFamily (turnedFamily Jr))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass R)) |
        1 / 5 < q.1} (o₂ x y z v))
  (ho₃ : ∀ x y z v (R : D.RectClass x y z v),
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
    (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) →
    IsRectangleOrientation (D.curve o) (D.curve i) (D.curve j) (D.curve l)
      (turnedFamily (turnedFamily (turnedFamily Jr)))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass R))) | 1 / 5 < q.1} (o₃ x y z v))
  {ε₁ ε₂ ε₃ : D.Generator i j → D.Generator i o → ℤ}
  (hε₁ : ∀ x v, IsUnit (ε₁ x v)) (hε₂ : ∀ x v, IsUnit (ε₂ x v)) (hε₃ : ∀ x v, IsUnit (ε₃ x v))
  (θ : D.Generator j l) (θ' : D.Generator l o)
  {η : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ}
  (hη : ∀ x y z v, IsUnit (η x y z v))
  {k₂ k₂' : D.Generator i j → D.Generator j l → D.Generator i o → ℤ}
  (hk₂ : ∀ x y v, IsUnit (k₂ x y v)) (hk₂' : ∀ x y v, IsUnit (k₂' x y v))
  {k₃ k₃' : D.Generator i j → D.Generator l o → D.Generator i o → ℤ}
  (hk₃ : ∀ x z v, IsUnit (k₃ x z v)) (hk₃' : ∀ x z v, IsUnit (k₃' x z v))

include hij hjl hlo hPl ho₀ ho₁ ho₂ ho₃ hε₁ hε₂ hε₃ hη hk₂ hk₂' hk₃ hk₃'

/-- **The value of a rigid rectangle up to the truncation is a unit.** -/
theorem isUnit_cornerValue {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o}
    (t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v)
    (hb : ∀ m r, HasRectangleWinding (D.w m) t.1.1 r → r ≤ (β : ℤ)) :
    IsUnit (cornerValue (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr o₀ o₁ o₂ o₃ ε₁ ε₂ ε₃
      θ θ' η k₂ k₂' k₃ k₃' x y z v t) := by
  obtain ⟨⟨R, hR⟩, q, hq⟩ := t
  have hio := (hij.trans hjl).trans hlo
  have hI := D.isCurveFamily_curve
  have h0 : 0 < q.1 := hq.1
  have hfr := hPl.frames x y z v R hb hR q hq
  -- the class and the rectangle in the three turns
  have hR₁ := hR.turnClass (hI i) (hI j) (hI o) (D.pair i j hij.ne).crosses
    (D.pair i o hio.ne).crosses
  have hR₂ := hR₁.turnClass (hI j) (hI l) (hI i) (D.pair j l hjl.ne).crosses
    (D.pair j i hij.ne').crosses
  have hR₃ := hR₂.turnClass (hI l) (hI o) (hI j) (D.pair l o hlo.ne).crosses
    (D.pair l j hjl.ne').crosses
  have hq₁ := turnPair_mem hq
  have hq₂ := turnPair_mem hq₁
  have hq₃ := turnPair_mem hq₂
  have e₂ : (turnPair (turnPair q)).1 = q.1 := dualHeight_dualHeight h0
  have e₃ : (turnPair (turnPair (turnPair q))).1 = dualHeight q.1 := congrArg dualHeight e₂
  have u₀ : 1 / 5 < q.1 → IsUnit (rigidRectangleSign (D.curve i) (D.curve j) (D.curve l)
      (D.curve o) Jr (o₀ x y z v) q) := fun h =>
    Int.isUnit_iff.2 ((ho₀ x y z v R hR hb).rigidRectangleSign_eq_one_or hR ⟨hq, h⟩ hq
      (hfr.1 h.le).1)
  have u₂ : 1 / 5 < q.1 → IsUnit (rigidRectangleSign (D.curve l) (D.curve o) (D.curve i)
      (D.curve j) (turnedFamily (turnedFamily Jr)) (o₂ x y z v) (turnPair (turnPair q))) :=
    fun h => Int.isUnit_iff.2 ((ho₂ x y z v R hR hb).rigidRectangleSign_eq_one_or hR₂
      ⟨hq₂, e₂.symm ▸ h⟩ hq₂ (hfr.1 h.le).2)
  have u₁ : ¬1 / 5 < q.1 → IsUnit (rigidRectangleSign (D.curve j) (D.curve l) (D.curve o)
      (D.curve i) (turnedFamily Jr) (o₁ x y z v) (turnPair q)) := fun h =>
    have hd := fifth_lt_dualHeight h0 (not_lt.1 h)
    Int.isUnit_iff.2 ((ho₁ x y z v R hR hb).rigidRectangleSign_eq_one_or hR₁ ⟨hq₁, hd⟩ hq₁
      (hfr.2 hd.le).1)
  have u₃ : ¬1 / 5 < q.1 → IsUnit (rigidRectangleSign (D.curve o) (D.curve i) (D.curve j)
      (D.curve l) (turnedFamily (turnedFamily (turnedFamily Jr))) (o₃ x y z v)
      (turnPair (turnPair (turnPair q)))) := fun h =>
    have hd := fifth_lt_dualHeight h0 (not_lt.1 h)
    Int.isUnit_iff.2 ((ho₃ x y z v R hR hb).rigidRectangleSign_eq_one_or hR₃
      ⟨hq₃, e₃.symm ▸ hd⟩ hq₃ (hfr.2 hd.le).2)
  simp only [cornerValue, absorbedValue, topValue, secondValue, thirdValue]
  split_ifs with hy hz h h h
  exacts [u₀ h, (hη ..).mul (u₁ h), ((hε₂ x v).mul (hε₁ x v)).mul ((hk₃ ..).mul (u₂ h)),
    (((hε₃ x v).mul (hε₂ x v)).mul (hε₁ x v)).mul ((hk₃' ..).mul (u₃ h)),
    ((hε₂ x v).mul (hε₁ x v)).mul ((hk₂ ..).mul (u₂ h)),
    (hε₁ x v).mul ((hk₂' ..).mul (u₁ h))]

variable (hJ : ∀ a b,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  {a : ∀ x x', Degeneration.Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ}
  (ha : ∀ x x' t, IsUnit (a x x' t))
  {b : ∀ y y', Degeneration.Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ}
  (hb : ∀ y y' t, IsUnit (b y y' t))
  {c : ∀ z z', Degeneration.Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ}
  (hc : ∀ z z' t, IsUnit (c z z' t))
  {d : ∀ v v', Degeneration.Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ}
  (hd : ∀ v v' t, IsUnit (d v v' t))
  {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ}
  (hs₁ : ∀ x y p t, IsUnit (s₁ x y p t))
  {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ}
  (hs₂ : ∀ p z v t, IsUnit (s₂ p z v t))
  {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ}
  (hs₃ : ∀ y z q t, IsUnit (s₃ y z q t))
  {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ}
  (hs₄ : ∀ x q v t, IsUnit (s₄ x q v t))
  {μ : D.Generator i j → ℤ} (hμ : ∀ x, IsUnit (μ x))

include hJ ha hb hc hd hs₁ hs₂ hs₃ hs₄ hμ

/-- **The values over a class up to the truncation are units.** -/
theorem isUnit_configurationSign_cornerValue {x : D.Generator i j} {v : D.Generator i o}
    {k : D.RectClass x θ θ' v} [Subsingleton (Fin D.k)] (m : Fin D.k)
    (hkβ : ∀ r, HasRectangleWinding (D.w m) k r → r ≤ (β : ℤ))
    (t : Weighted.RectangleConfigurations (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr x θ θ' v)
    (ht : Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := θ) (z := θ') (v := v) t = k) :
    IsUnit (configurationSign a b c d s₁ s₂ s₃ s₄ (cornerValue (D.curve i) (D.curve j)
      (D.curve l) (D.curve o) Jr o₀ o₁ o₂ o₃ ε₁ ε₂ ε₃ θ θ' η k₂ k₂' k₃ k₃')
      (fun _ => 1) (fun _ _ => 1) μ x θ θ' v t) := by
  have hio := (hij.trans hjl).trans hlo
  have off : ∀ {q : D.Surface}, q ∉ (⋃ c, familySet D.curve c) → ∀ d c,
      q ∉ (range ∘ D.curve d) c := fun hq d c => D.notMem_circle hq d c
  have hwm : ∀ c r, HasRectangleWinding (D.w c) k r → r ≤ (β : ℤ) := fun c r hr =>
    hkβ r (Subsingleton.elim c m ▸ hr)
  rcases t with ((((⟨p, T₁, T₂⟩ | ⟨q, T₃, T₄⟩) | ⟨x', A, R⟩) | ⟨y', B, R⟩) | ⟨z', C, R⟩) |
      ⟨v', R, E⟩ <;>
    simp only [configurationSign, one_mul] <;> simp only [Weighted.rectangleGlue] at ht
  · exact (hs₁ ..).mul (hs₂ ..)
  · exact (hμ x).mul ((hs₃ ..).mul (hs₄ ..))
  · obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := A
    exact (ha ..).mul (isUnit_cornerValue hij hjl hlo hPl ho₀ ho₁ ho₂ ho₃ hε₁ hε₂ hε₃ θ θ' hη hk₂
      hk₂' hk₃ hk₃' R (Δ.winding_le_of_splice hij.ne (hJ i j) hu
        (fun t ht n r => hasRectangleWinding_spliceRectangleFirst (off ht i) (off ht j) (off ht l)
          (off ht o)) (ht.symm ▸ hwm)))
  · obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := B
    exact (hb ..).mul (isUnit_cornerValue hij hjl hlo hPl ho₀ ho₁ ho₂ ho₃ hε₁ hε₂ hε₃ θ θ' hη hk₂
      hk₂' hk₃ hk₃' R (Δ.winding_le_of_splice hjl.ne (hJ j l) hu
        (fun t ht n r => hasRectangleWinding_spliceRectangleSecond (off ht i) (off ht j) (off ht l)
          (off ht o)) (ht.symm ▸ hwm)))
  · obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := C
    exact (hc ..).mul (isUnit_cornerValue hij hjl hlo hPl ho₀ ho₁ ho₂ ho₃ hε₁ hε₂ hε₃ θ θ' hη hk₂
      hk₂' hk₃ hk₃' R (Δ.winding_le_of_splice hlo.ne (hJ l o) hu
        (fun t ht n r => hasRectangleWinding_spliceRectangleThird (off ht i) (off ht j) (off ht l)
          (off ht o)) (ht.symm ▸ hwm)))
  · obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := E
    exact (isUnit_cornerValue hij hjl hlo hPl ho₀ ho₁ ho₂ ho₃ hε₁ hε₂ hε₃ θ θ' hη hk₂
      hk₂' hk₃ hk₃' R (Δ.winding_le_of_splice hio.ne (hJ i o) hu
        (fun t ht n r hn hr => add_comm n r ▸ hasRectangleWinding_spliceRectangleLast (off ht i)
          (off ht j) (off ht l) (off ht o) hr hn) (ht.symm ▸ hwm))).mul (hd ..)

end FloerTheory.RectangleSigns

end
