/-
Adjoint defects of functions.
-/
import Canon.Lemmas.ConformalNet.Dual.TriangleMirroredFirst
import Canon.Lemmas.FurtherNotions.ConformalNets.PointAdjunction
import Canon.Lemmas.FurtherNotions.ConformalNets.PointCoordinates
import Canon.Lemmas.FurtherNotions.ConformalNets.PointIso
import Canon.Lemmas.FurtherNotions.ConformalNets.PointTriangle

/-!
# Adjoint defects of functions

Let `F` be a defect of functions on a set `S` over two nets, and `G` a defect of functions on `T` in
the other direction. They are adjoint exactly when `S` and `T` are isomorphic over the points of the
two nets. For this the unit and the counit of an adjunction are written as functions on two sets of
pairs of points.

## Main results

* `FurtherNotions.ConformalNets.exists_sectorCoordinates`: sectors between defects of functions.
* `FurtherNotions.ConformalNets.exists_equiv_of_adjunction`,
  `FurtherNotions.ConformalNets.nonempty_adjunction_of_equiv`: adjoint defects of functions.
-/

open VonNeumannAlgebra GroupVonNeumann ConformalNet
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {X Y S T : Type} {a : X → NetPoint A} (ha : IsPointNet a)
  {b : Y → NetPoint B} (hb : IsPointNet b)

include ha in
/-- In a net of functions an interval has the algebra of every interval into which it embeds. -/
theorem IsPointNet.exists_map_eq {I J : Interval} (f : Interval.Emb I J) (z : (A.alg J).Elements) :
    ∃ x, A.map f x = z := by
  obtain ⟨x, hx⟩ := (ha.coordinates I).exists_eq (fun k => (a k).character J z) ‖z.1‖ fun k =>
    norm_character_le _ z
  exact ⟨x, (ha.coordinates J).ext fun k => ((a k).natural f x).trans (hx k)⟩

include ha in
/-- Its points are different. -/
theorem IsPointNet.eq_of_character_eq {I : Interval} {x y : X}
    (h : ∀ z, (a x).character I z = (a y).character I z) : x = y := by
  obtain ⟨z, hz⟩ := (ha.coordinates I).exists_eq (fun k => delta y k) 1 fun k =>
    (lp.norm_apply_le_norm two_ne_zero (delta y) k).trans (norm_delta y).le
  have h1 := h z
  rw [hz, hz, delta_apply_self] at h1
  by_contra hxy
  rw [delta_apply_ne hxy] at h1
  exact zero_ne_one h1

section Eigenvectors

variable {D E : BicolouredNet A B} {H : Sector D E} {v : H.space} (hv : v ≠ 0)
  {d : DefectPoint D} {e : DefectPoint E}
  (hu : ∀ x, H.upper _ isUpper_standard x v = d.character _ x • v)
  (hl : ∀ y, H.lower _ isLower_standard_reverse y v = e.character _ y • v)

include ha hv hu hl in
/-- The two points of an eigenvector agree on the white side. -/
theorem eq_of_white {x y : X} (hd : d.white = a x) (he : e.white = a y) : x = y := by
  let J₁ : Interval := ⟨-1, -1 / 2, by norm_num⟩
  let J₂ : Interval := ⟨-3 / 2, -1, by norm_num⟩
  let K : Interval := ⟨-3 / 2, -1 / 2, by norm_num⟩
  have h₁ : J₁.IsWhite := ⟨by norm_num [J₁], by norm_num [J₁]⟩
  have h₂ : J₂.IsWhite := ⟨by norm_num [J₂], by norm_num [J₂]⟩
  have hK : K.IsWhite := ⟨by norm_num [K], by norm_num [K]⟩
  refine ha.eq_of_character_eq (I := K) fun z => ?_
  obtain ⟨x₁, h1⟩ := ha.exists_map_eq (Interval.Emb.incl (I := J₁) (J := K)
    (by norm_num [J₁, K]) le_rfl) z
  obtain ⟨x₂, h2⟩ := ha.exists_map_eq (Interval.Emb.incl (I := J₂) (J := K) le_rfl
    (by norm_num [J₂, K])) z
  have e1 : H.white K hK z v = (a x).character K z • v := by
    rw [← h1, H.white_incl h₁ hK, ← H.upper_white h₁ isUpper_standard le_rfl, hu, d.natural_white,
      hd, (a x).natural]
  have e2 : H.white K hK z v = (a y).character K z • v := by
    rw [← h2, H.white_incl h₂ hK, ← H.lower_white h₂ isLower_standard_reverse
      (by norm_num [J₂, standard, BiInterval.reverse]), hl, e.natural_white, he, (a y).natural]
  exact smul_left_injective ℂ hv (e1.symm.trans e2)

include hb hv hu hl in
/-- They agree on the black side. -/
theorem eq_of_black {x y : Y} (hd : d.black = b x) (he : e.black = b y) : x = y := by
  let J₁ : Interval := ⟨1 / 2, 1, by norm_num⟩
  let J₂ : Interval := ⟨1, 3 / 2, by norm_num⟩
  let K : Interval := ⟨1 / 2, 3 / 2, by norm_num⟩
  have h₁ : J₁.IsBlack := ⟨by norm_num [J₁], by norm_num [J₁]⟩
  have h₂ : J₂.IsBlack := ⟨by norm_num [J₂], by norm_num [J₂]⟩
  have hK : K.IsBlack := ⟨by norm_num [K], by norm_num [K]⟩
  refine hb.eq_of_character_eq (I := K) fun z => ?_
  obtain ⟨x₁, h1⟩ := hb.exists_map_eq (Interval.Emb.incl (I := J₁) (J := K) le_rfl
    (by norm_num [J₁, K])) z
  obtain ⟨x₂, h2⟩ := hb.exists_map_eq (Interval.Emb.incl (I := J₂) (J := K)
    (by norm_num [J₂, K]) le_rfl) z
  have e1 : H.black K hK z v = (b x).character K z • v := by
    rw [← h1, H.black_incl h₁ hK, ← H.upper_black h₁ isUpper_standard le_rfl, hu, d.natural_black,
      hd, (b x).natural]
  have e2 : H.black K hK z v = (b y).character K z • v := by
    rw [← h2, H.black_incl h₂ hK, ← H.lower_black h₂ isLower_standard_reverse
      (by norm_num [J₂, standard, BiInterval.reverse]), hl, e.natural_black, he, (b y).natural]
  exact smul_left_injective ℂ hv (e1.symm.trans e2)

end Eigenvectors

/-- **A sector between defects of functions has coordinates**, and every one of them has an
eigenvector of the two halves. -/
theorem exists_sectorCoordinates {D E : BicolouredNet A B} {d : S → DefectPoint D}
    (hd : IsPointDefect d) {e : T → DefectPoint E} (he : IsPointDefect e) (H : Sector D E) :
    ∃ (W : Type) (σ : W → S) (τ : W → T) (c : BimoduleCoordinates H.toBimodule W),
      (∀ u, c.left u = (d (σ u)).character standard) ∧
      (∀ u, c.right u = (e (τ u)).character standard) ∧ ∀ u, ∃ v : H.space, v ≠ 0 ∧
        (∀ x, H.upper _ isUpper_standard x v = (d (σ u)).character _ x • v) ∧
        ∀ y, H.lower _ isLower_standard_reverse y v = (e (τ u)).character _ y • v := by
  obtain ⟨W, σ, τ, c, hl, hr⟩ := exists_bimoduleCoordinates (hd.coordinates standard)
    (he.coordinates standard) H.toBimodule
  refine ⟨W, σ, τ, c, hl, hr, fun u => ?_⟩
  obtain ⟨⟨h1, h2⟩, h0⟩ := c.isEigenvector u
  refine ⟨_, h0, fun x => (h1 x).trans (congrArg (fun α => α x • _) (hl u)), fun y => ?_⟩
  obtain ⟨y, rfl⟩ := E.map_flip_surjective standard y
  rw [(e (τ u)).natural]
  exact (h2 y).trans (congrArg (fun α => α y • _) (hr u))

section Adjoint

variable {F : BicolouredNet A B} {G : BicolouredNet B A} {s : S → DefectPoint F}
  {t : T → DefectPoint G} {w : S → X} {k : S → Y} {k' : T → Y} {w' : T → X}

include ha hb in
/-- **Adjoint defects of functions have the same points.** -/
theorem exists_equiv_of_adjunction (hA : A.IsConformal) (hB : B.IsConformal) (hF : F.IsDefect)
    (hG : G.IsDefect) (hs : IsPointDefect s) (ht : IsPointDefect t)
    (hw : ∀ i, (s i).white = a (w i)) (hk : ∀ i, (s i).black = b (k i))
    (hk' : ∀ i, (t i).white = b (k' i)) (hw' : ∀ i, (t i).black = a (w' i))
    (adj : BicolouredNet.Adjunction F G) :
    ∃ e : S ≃ T, (∀ i, w' (e i) = w i) ∧ ∀ i, k' (e i) = k i := by
  obtain ⟨f, hf⟩ := exists_areFusionPoints hB hb adj.fusionFG hs ht hk hk'
    (isFibreProduct_subtype k k')
  obtain ⟨g, hg⟩ := exists_areFusionPoints hA ha adj.fusionGF ht hs hw' hw
    (isFibreProduct_subtype w' w)
  obtain ⟨W₁, y, r₁, c₁, hl₁, hr₁, hv₁⟩ :=
    exists_sectorCoordinates hb.identity hg.isPointDefect adj.unit
  obtain ⟨W₂, r₂, x, c₂, hl₂, hr₂, hv₂⟩ :=
    exists_sectorCoordinates hf.isPointDefect ha.identity adj.counit
  have hy : ∀ u, y u = k (r₁ u).1.2 ∧ y u = k' (r₁ u).1.1 := fun u => by
    obtain ⟨v, hv, h1, h2⟩ := hv₁ u
    exact ⟨eq_of_black hb hv h1 h2 rfl ((hg.black _).trans (hk _)),
      eq_of_white hb hv h1 h2 rfl ((hg.white _).trans (hk' _))⟩
  have hx : ∀ u, w (r₂ u).1.1 = x u ∧ w' (r₂ u).1.2 = x u := fun u => by
    obtain ⟨v, hv, h1, h2⟩ := hv₂ u
    exact ⟨eq_of_white ha hv h1 h2 ((hf.white _).trans (hw _)) rfl,
      eq_of_black ha hv h1 h2 ((hf.black _).trans (hw' _)) rfl⟩
  have hk₁ : ∀ u, k (r₁ u).1.2 = k' (r₁ u).1.1 := fun u => (hy u).1.symm.trans (hy u).2
  have hw₂ : ∀ u, w' (r₂ u).1.2 = w (r₂ u).1.1 := fun u => (hx u).2.trans (hx u).1.symm
  have hη : adj.unit.toBimodule.IsUnitarilyEquivalent
      (pointUnit hk hk' hg (fun u => (r₁ u).2) hk₁).toBimodule :=
    c₁.isUnitarilyEquivalent (pointCoordinates _ _ _ _)
      (funext fun u => (hl₁ u).trans (by rw [(hy u).1]; rfl)) (funext hr₁)
  have hε : adj.counit.toBimodule.IsUnitarilyEquivalent
      (pointCounit hw hw' hf (fun u => (r₂ u).2) hw₂).toBimodule :=
    c₂.isUnitarilyEquivalent (pointCoordinates _ _ _ _) (funext hl₂)
      (funext fun u => (hr₂ u).trans (by rw [← (hx u).1]; rfl))
  obtain ⟨h₁, h₁'⟩ := eq_and_bijective_of_satisfiesTriangle ha hb hs hw hk hk' hw' hf hg
    (fun u => (r₁ u).2) hk₁ (fun u => (r₂ u).2) hw₂ hA hB hF adj.triangle hη hε
  obtain ⟨h₂, h₂'⟩ := eq_and_bijective_of_satisfiesTriangle' ha hb ht hw hk hk' hw' hf hg
    (fun u => (r₁ u).2) hk₁ (fun u => (r₂ u).2) hw₂ hA hB hG adj.triangle' hη hε
  let e₁ := Equiv.ofBijective _ h₁'
  let e₂ := Equiv.ofBijective _ h₂'
  let e : {r : W₁ × W₂ // (r₁ r.1).1.1 = (r₂ r.2).1.2} ≃
      {r : W₁ × W₂ // (r₁ r.1).1.2 = (r₂ r.2).1.1} :=
    { toFun := fun r => ⟨r.1, (h₁ r).symm⟩
      invFun := fun r => ⟨r.1, (h₂ r).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ∀ i, w' (e₂ (e i)) = w (e₁ i) ∧ k' (e₂ (e i)) = k (e₁ i) := fun i =>
    ⟨hw₂ _, (r₂ _).2.symm⟩
  refine ⟨(e₁.symm.trans e).trans e₂, fun i => ?_, fun i => ?_⟩
  · exact (he (e₁.symm i)).1.trans (congrArg w (e₁.apply_symm_apply i))
  · exact (he (e₁.symm i)).2.trans (congrArg k (e₁.apply_symm_apply i))

include ha hb in
/-- Defects of functions with the same points are adjoint. -/
theorem nonempty_adjunction_of_equiv (hs : IsPointDefect s) (ht : IsPointDefect t)
    (hw : ∀ i, (s i).white = a (w i)) (hk : ∀ i, (s i).black = b (k i))
    (hk' : ∀ i, (t i).white = b (k' i)) (hw' : ∀ i, (t i).black = a (w' i)) (e : S ≃ T)
    (hew : ∀ i, w' (e i) = w i) (hek : ∀ i, k' (e i) = k i) :
    Nonempty (BicolouredNet.Adjunction F G) := by
  classical
  let adj := spanAdjunction ha hb w k
  let β : DefectIso F (spanDefect a b w k) := pointIso hs (.refl S) hw hk
  let γ : DefectIso G (spanDefect b a k w) :=
    pointIso ht e (fun i => (hk' _).trans (congrArg b (hek i)))
      fun i => (hw' _).trans (congrArg a (hew i))
  exact ⟨⟨_, _, adj.fusionFG.congr β γ (.refl _), adj.fusionGF.congr γ β (.refl _), _, _,
    BicolouredNet.satisfiesTriangle_congr adj.triangle β γ (.refl _) (.refl _) (κ₁' := .refl _)
      (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl,
    BicolouredNet.satisfiesTriangle'_congr adj.triangle' β γ (.refl _) (.refl _) (κ₁' := .refl _)
      (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl⟩⟩

end Adjoint

end FurtherNotions.ConformalNets
