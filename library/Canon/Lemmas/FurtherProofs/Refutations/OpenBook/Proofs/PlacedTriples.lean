/-
Lemmas only: homogeneous images for three families of a multi-diagram and related circles.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ChangedTriples
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReorderedTriples

/-!
# Homogeneous images and the families of a multi-diagram

Let three families of circles on the surface of a multi-diagram have a homogeneous image.  Then so
have three families of the multi-diagram that are the same circles, in the case of the first two,
and related ones in that of the last.  This applies to the first three families of the quadruple of
a frame for the surgery triangle.

## Main results

* `FurtherProofs.OpenBook.HasHomogeneousTriple.of_circles`: the statement above.
* `FurtherProofs.OpenBook.HasHomogeneousTriple.quadruple`: the quadruple of a frame.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass FloerTheory.BorderedUniqueness
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily)
open FloerAnalysis.Surgery (TriangleFrame)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

/-- Admissibility depends on the circles alone. -/
theorem isAdmissible_of_range_eq {E : PointedDiagram} {n : ℕ} {c c' : Fin n → CircleFamily E}
    (h : AreFamilies E c) (h' : AreFamilies E c')
    (hr : ∀ i, range (range ∘ c' i) = range (range ∘ c i)) (hA : h.multi.IsAdmissible) :
    h'.multi.IsAdmissible := by
  have hs : ∀ i, ⋃ k, range (c' i k) = ⋃ k, range (c i k) := fun i =>
    circleSet_eq_of_range_eq (hr i)
  simp only [MultiDiagram.IsAdmissible, MultiDiagram.IsMultiPeriodicDomain] at hA ⊢
  simp only [hs]
  exact hA

variable {N : ℕ} {Q : MultiDiagram N} {m : Fin Q.k} {i j l : Fin N}

/-- Whether a set of generators is closed under classes depends on the circles alone. -/
theorem isClassClosed_of_range_eq {hij : i ≠ j} {n : ℕ} {c : Fin n → CircleFamily (Q.pair i j hij)}
    (g : AreFamilies (Q.pair i j hij) c) {a b : Fin n} {hab : a ≠ b}
    (ha : range (range ∘ Q.curve i) = range (range ∘ c a))
    (hb : range (range ∘ Q.curve j) = range (range ∘ c b))
    {T : Set (SymmetricProductSpace Q.Surface Q.d)}
    (hT : IsClassClosed (g.multi.pair a b hab) (Subtype.val ⁻¹' T)) :
    IsClassClosed (Q.pair i j hij) (Subtype.val ⁻¹' T) := by
  have e : ∀ {a : Fin n} {i : Fin N}, range (range ∘ Q.curve i) = range (range ∘ c a) →
      torus (range ∘ Q.curve i) = torus (range ∘ c a) := fun {a i} h =>
    have ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq injective_id (g.isDiagramFamily a).disjoint
      (Q.curve_disjoint i) h.symm
    torus_eq_of_perm fun k => (hπ k).trans (image_id _)
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  change Nonempty (WhitneyClass (torus (range ∘ Q.curve i)) (torus (range ∘ Q.curve j)) x y) at hxy
  rw [e ha, e hb] at hxy
  exact hT ⟨x, e ha ▸ hx.1, e hb ▸ hx.2⟩ ⟨y, e ha ▸ hy.1, e hb ▸ hy.2⟩ hxy

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Related circles.**  Three families of a multi-diagram have a homogeneous image when three
families of circles have one whose first two have the same circles and whose last one is related. -/
theorem HasHomogeneousTriple.of_circles (hk : Q.k = 1) (hQ : Q.IsAdmissible) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {c : Fin 3 → CircleFamily (Q.pair i j hij)}
    (g : AreFamilies (Q.pair i j hij) c) (hg : g.multi.IsAdmissible)
    (h0 : range (range ∘ Q.curve i) = range (range ∘ c 0))
    (h1 : range (range ∘ Q.curve j) = range (range ∘ c 1))
    (h2 : AreEquivalentFamilies (Q.w m) (c 2) (Q.curve l))
    (hs : IsPureIn (windingSpan (range (range ∘ c 1)) ⊔ windingSpan (range (range ∘ c 2))))
    {T : Set (SymmetricProductSpace Q.Surface Q.d)}
    (hT : IsClassClosed (g.multi.pair 0 1 (by decide)) (Subtype.val ⁻¹' T)) {n : ℕ}
    (H : HasHomogeneousTriple g.multi m 0 1 2 n (Subtype.val ⁻¹' T)) :
    HasHomogeneousTriple Q m i j l n (Subtype.val ⁻¹' T) := by
  have he := injective_vec₃ hij hjl hil
  have r : AreFamilies (Q.pair i j hij) (Q.curve ∘ ![i, j, l]) :=
    (areFamilies_curve Q hij).comp he (by norm_num)
  have hr : r.multi.IsAdmissible := isAdmissible_face hQ he (by norm_num)
  have hc : ∀ o, IsDiagramFamily (Q.pair i j hij) ((![c 0, c 1, Q.curve l] : Fin 3 → _) o) := by
    intro o
    fin_cases o
    exacts [g.isDiagramFamily 0, g.isDiagramFamily 1, r.isDiagramFamily 2]
  have hrc : ∀ o, range (range ∘ (![c 0, c 1, Q.curve l] : Fin 3 → _) o) =
      range (range ∘ (Q.curve ∘ ![i, j, l]) o) := by
    intro o
    fin_cases o
    exacts [h0.symm, h1.symm, rfl]
  have s : AreFamilies (Q.pair i j hij) ![c 0, c 1, Q.curve l] := r.of_range_eq hc hrc
  have hs' : s.multi.IsAdmissible := isAdmissible_of_range_eq r s hrc hr
  have H₁ : HasHomogeneousTriple s.multi m 0 1 2 n (Subtype.val ⁻¹' T) :=
    HasHomogeneousTriple.of_areEquivalentFamilies hk g s hg hs' rfl rfl h2 hs hT hT H
  have H₂ : HasHomogeneousTriple r.multi m 0 1 2 n (Subtype.val ⁻¹' T) :=
    HasHomogeneousTriple.of_range_eq hk s r hs' (fun o => (hrc o).symm) hT H₁
  have hT' : IsClassClosed (Q.pair i j hij) (Subtype.val ⁻¹' T) :=
    isClassClosed_of_range_eq g h0 h1 hT
  have H₃ : HasHomogeneousTriple (Q.face ![i, j, l] he (by norm_num)) m 0 1 2 n
    (Subtype.val ⁻¹' T) := H₂
  exact (hasHomogeneousTriple_face_iff (D := Q) he (by norm_num) (a := 0) (b := 1) (c := 2) hk hQ
    fun _ => hT').1 H₃

/-- **The quadruple of a frame.**  Its first three families have a homogeneous image when a triple
has one whose first two families are the same circles and whose last one is related to the middle
family.  The generators of the first pair are given by their points. -/
theorem HasHomogeneousTriple.quadruple {T : MultiDiagram 3} {t : ℕ} [Nonempty T.Surface]
    {F : TriangleFrame T.Surface t} {V K : Set T.Surface} {circ : T.Surface → Fin (t + 1)}
    {lo hi : T.Surface → ℝ} {ch : T.Surface → OpenPartialHomeomorph (univ : Set T.Surface) ℂ}
    {q : T.Surface → ZMod 4 → T.Surface} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
    (hs : F.IsSmall V K circ lo hi ch q hε hε') (hS : _root_.Surface.IsOfType T.Surface (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hQ : (F.quadruple hs hS hc).IsAdmissible) (hk : T.k = 1) (hT : T.IsAdmissible) {m : Fin T.k}
    (hw : T.w m = F.base) (hd : t + 1 = T.d)
    (h0 : range (range ∘ F.lower) = range (range ∘ T.curve 0))
    (h1 : range (range ∘ F.meridianSystem) = range (range ∘ T.curve 1))
    (h2 : AreEquivalentFamilies F.base (fun i => T.curve 2 (Fin.cast hd i))
      (F.middleSystem hε hε'))
    (hp : HasSubordinatePosition (T.curve 1) (T.curve 2) (T.w m) 1)
    {G : Set (T.Generator 0 1)} (hG : IsClassClosed (T.pair 0 1 (by decide)) G) {n : ℕ}
    (H : HasHomogeneousTriple T m 0 1 2 n G) :
    IsClassClosed ((F.quadruple hs hS hc).pair 0 1 (by decide)) {y | ∃ x ∈ G, HEq x.1 y.1} ∧
      HasHomogeneousTriple (F.quadruple hs hS hc) (0 : Fin 1) 0 1 2 n
        {y | ∃ x ∈ G, HEq x.1 y.1} := by
  have g₀ := areFamilies_curve T (i := 0) (j := 1) (by decide)
  revert T
  rintro ⟨h₁, g, k, d, h₂, -, S, -, c, w, h₃, h₄, h₅, -, -, h₆, h₇⟩
  dsimp only
  intro _ (F : TriangleFrame S t) V K circ lo hi (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) q
    hs hS hc hQ hk hT m hw hd h0 h1 h2 hp G hG H g₀
  subst hd hk
  obtain rfl : g = t + 1 := by omega
  have hw' : w = fun _ => F.base := funext fun i => (congrArg w (Subsingleton.elim i m)).trans hw
  subst hw'
  obtain rfl : m = 0 := Subsingleton.elim _ _
  have g : AreFamilies ((F.quadruple hs hS hc).pair 0 1 (by decide)) c :=
    ⟨h₁, fun i => ⟨h₃ i, h₄ i, fun m => h₆ m i, h₇ i⟩, h₅, g₀.no_triple⟩
  have hG' : Subtype.val ⁻¹' (Subtype.val '' G) = G := preimage_image_eq _ Subtype.val_injective
  have e : {y : (F.quadruple hs hS hc).Generator 0 1 | ∃ x ∈ G, HEq x.1 y.1} =
      Subtype.val ⁻¹' (Subtype.val '' G) := by
    ext y
    exact exists_congr fun x => and_congr_right fun _ => heq_iff_eq
  rw [e]
  rw [← hG'] at hG H
  exact ⟨isClassClosed_of_range_eq (Q := F.quadruple hs hS hc) g h0 h1 hG,
    HasHomogeneousTriple.of_circles (Q := F.quadruple hs hS hc) (m := (0 : Fin 1)) (i := 0)
      (j := 1) (l := 2) rfl hQ (by decide) (by decide) (by decide) g hT h0 h1 h2
      (isPureIn_of_hasSubordinatePosition (E := g.multi.pair 1 2 (by decide)) rfl (0 : Fin 1) hp)
      hG H⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
