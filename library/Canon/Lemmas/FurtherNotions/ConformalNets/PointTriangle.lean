/-
The triangle identities for defects and sectors of functions.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorRelabel
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet
import Canon.Lemmas.FurtherNotions.ConformalNets.PointIdentity

/-!
# The triangle identities for functions

Let `F` and `G` be defects of functions on the sets `S` and `T`, and let unit and counit consist of
the functions on two sets over `T × S` and `S × T`. The triangle identity on `F` says that the pairs
of elements over one point of `T` are the points of the diagonal of `S`, each once; the one on `G`
says the same with `S` and `T` exchanged.

## Main definitions

* `FurtherNotions.ConformalNets.pointUnit`, `FurtherNotions.ConformalNets.pointCounit`: units and counits.

## Main results

* `FurtherNotions.ConformalNets.exists_areFusionPoints`: the points of a fusion.
* `FurtherNotions.ConformalNets.eq_and_bijective_of_satisfiesTriangle`,
  `FurtherNotions.ConformalNets.eq_and_bijective_of_satisfiesTriangle'`: the two identities.
-/

open VonNeumannAlgebra GroupVonNeumann ConformalNet Filter Topology
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse)
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Characters

variable {M N : VonNeumannAlgCat.{0}}

/-- No element of the unit ball is near an element outside. -/
theorem comap_inf_ball_eq_bot {x : M.Elements} (hx : 1 < ‖(x.1 : M.space →L[ℂ] M.space)‖) :
    comap toWOT (𝓝 (toWOT x)) ⊓
      𝓟 {y : M.Elements | ‖(y.1 : M.space →L[ℂ] M.space)‖ ≤ 1} = ⊥ := by
  by_contra h
  have : (comap toWOT (𝓝 (toWOT x)) ⊓
      𝓟 {y : M.Elements | ‖(y.1 : M.space →L[ℂ] M.space)‖ ≤ 1}).NeBot := ⟨h⟩
  refine hx.not_ge (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_)
  have h1 : Tendsto (fun y : M.Elements => ‖⟪x.1 v, y.1 v⟫_ℂ‖) _ _ :=
    ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      (tendsto_comap (f := (toWOT : M.Elements → M.space →WOT[ℂ] M.space)) (x := 𝓝 (toWOT x))))
        v (x.1 v)).norm.mono_left
          (inf_le_left (b := 𝓟 {y : M.Elements | ‖(y.1 : M.space →L[ℂ] M.space)‖ ≤ 1}))
  have h2 : ‖⟪x.1 v, x.1 v⟫_ℂ‖ ≤ ‖x.1 v‖ * ‖v‖ := le_of_tendsto h1 <|
    mem_inf_of_right <| mem_principal.2 fun y (hy : ‖y.1‖ ≤ 1) =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((y.1.le_opNorm v).trans
        (mul_le_of_le_one_left (norm_nonneg v) hy)) (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h2
  rw [one_mul]
  by_contra hlt
  exact hlt (le_of_mul_le_mul_left h2 ((norm_nonneg v).trans_lt (not_le.1 hlt)))

/-- A normal character pulled back along a normal homomorphism is normal. -/
theorem IsNormalCharacter.comp {χ : N.Elements →⋆ₐ[ℂ] ℂ} (hχ : IsNormalCharacter χ)
    (φ : NormalStarAlgHom M.alg N.alg) : IsNormalCharacter (χ.comp φ.toStarAlgHom) := fun x => by
  by_cases hx : ‖(x.1 : M.space →L[ℂ] M.space)‖ ≤ 1
  · exact (hχ (φ x)).comp <| tendsto_inf.2 ⟨tendsto_comap_iff.2 (φ.isNormal.2 x hx),
      tendsto_principal.2 <| mem_inf_of_right <| mem_principal.2 fun y hy =>
        (φ.isNormal.1 y).trans hy⟩
  · rw [comap_inf_ball_eq_bot (not_le.1 hx)]
    exact tendsto_bot

end Characters

section Coordinates

variable {M N : VonNeumannAlgCat.{0}} {S R : Type}

/-- An intertwiner of multiplications sends a basis vector to a function on the points with the same
character. -/
theorem apply_delta_eq_zero {χ : S → (M.Elements →⋆ₐ[ℂ] ℂ)} (hχ : IsCoordinates χ)
    {χ' : R → (M.Elements →⋆ₐ[ℂ] ℂ)} {V : GroupL2 R ≃ₗᵢ[ℂ] GroupL2 S}
    (hV : ∀ x v, V (multiply χ' x v) = multiply χ x (V v)) {r : R} {s t : S} (hr : χ' r = χ t)
    (hs : s ≠ t) : V (delta r) s = 0 := by
  obtain ⟨x, hx⟩ := hχ.exists_eq (fun k => delta t k) 1 fun k =>
    (lp.norm_apply_le_norm two_ne_zero (delta t) k).trans (norm_delta t).le
  have h := congrArg (fun v : GroupL2 S => v s) (hV x (delta r))
  simp only [multiply_delta, hr, hx, delta_apply_self, one_smul, multiply_apply,
    delta_apply_ne hs, zero_mul] at h
  exact h

/-- A unitary that sends basis vectors to multiples of basis vectors is a bijection of the two
bases. -/
theorem bijective_of_apply_delta {V : GroupL2 R ≃ₗᵢ[ℂ] GroupL2 S} {p : R → S}
    (h : ∀ r s, s ≠ p r → V (delta r) s = 0) : Function.Bijective p := by
  have hV : ∀ r, V (delta r) = V (delta r) (p r) • delta (p r) := fun r => by
    refine lp.ext (funext fun s => ?_)
    show _ = V (delta r) (p r) * delta (p r) s
    by_cases hs : s = p r
    · rw [hs, delta_apply_self, mul_one]
    · rw [delta_apply_ne hs, mul_zero, h r s hs]
  have hne : ∀ r, V (delta r) (p r) ≠ 0 := fun r h0 => by
    have h1 := hV r
    rw [h0, zero_smul] at h1
    have h2 := norm_delta r
    rw [← V.norm_map, h1, norm_zero] at h2
    exact zero_ne_one h2
  refine ⟨fun r r' hr => ?_, fun s => ?_⟩
  · by_contra hrr
    have h1 : ⟪V (delta r), V (delta r')⟫_ℂ = 0 := by
      rw [V.inner_map_map, inner_delta_left, delta_apply_ne hrr]
    rw [hV r, hV r', hr, inner_smul_left, inner_smul_right, inner_delta_left, delta_apply_self,
      mul_one, mul_eq_zero] at h1
    exact h1.elim (fun h => hne r (hr ▸ (map_eq_zero _).1 h)) (hne r')
  · by_contra hs
    push Not at hs
    have h1 : V.symm (delta s) = 0 := lp.ext <| funext fun r => by
      have h2 : ⟪delta r, V.symm (delta s)⟫_ℂ = ⟪V (delta r), delta s⟫_ℂ := by
        rw [← V.inner_map_map, V.apply_symm_apply]
      rw [← inner_delta_left, h2, hV r, inner_smul_left, inner_delta_left,
        delta_apply_ne (hs r), mul_zero]
      rfl
    have h2 := norm_delta s
    rw [← V.symm.norm_map, h1, norm_zero] at h2
    exact zero_ne_one h2

variable {χ : S → (M.Elements →⋆ₐ[ℂ] ℂ)} {ψ : S → (N.Elements →⋆ₐ[ℂ] ℂ)}
  {X X' : Bimodule M.alg N.alg}

/-- **Coordinates of the standard form are unique**: if two algebras of functions on `S` act on a
bimodule as on `ℓ²(S)`, then any other coordinates identify its index set with `S`. -/
theorem BimoduleCoordinates.eq_and_bijective (c : BimoduleCoordinates X R)
    (c' : BimoduleCoordinates X' S) (h : X.IsUnitarilyEquivalent X') (hχ : IsCoordinates χ)
    (hψ : IsCoordinates ψ) (hl' : c'.left = χ) (hr' : c'.right = ψ) {p q : R → S}
    (hl : ∀ r, c.left r = χ (p r)) (hr : ∀ r, c.right r = ψ (q r)) :
    p = q ∧ Function.Bijective p := by
  obtain ⟨U, hUl, hUr⟩ := h
  let V : GroupL2 R ≃ₗᵢ[ℂ] GroupL2 S := (c.unitary.symm.trans U).trans c'.unitary
  have hVl : ∀ x v, V (multiply c.left x v) = multiply χ x (V v) := fun x v => by
    show c'.unitary (U (c.unitary.symm _)) = multiply χ x (c'.unitary (U (c.unitary.symm v)))
    rw [← hl', ← c'.left_apply, ← hUl]
    refine congrArg (fun u => c'.unitary (U u)) (c.unitary.injective ?_)
    rw [c.left_apply, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hVr : ∀ y v, V (multiply c.right y v) = multiply ψ y (V v) := fun y v => by
    show c'.unitary (U (c.unitary.symm _)) = multiply ψ y (c'.unitary (U (c.unitary.symm v)))
    rw [← hr', ← c'.right_apply, ← hUr]
    refine congrArg (fun u => c'.unitary (U u)) (c.unitary.injective ?_)
    rw [c.right_apply, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have h1 : ∀ r s, s ≠ p r → V (delta r) s = 0 := fun r s => apply_delta_eq_zero hχ hVl (hl r)
  have h2 : ∀ r s, s ≠ q r → V (delta r) s = 0 := fun r s => apply_delta_eq_zero hψ hVr (hr r)
  refine ⟨funext fun r => ?_, bijective_of_apply_delta h1⟩
  by_contra hne
  have h3 : V (delta r) = 0 := lp.ext <| funext fun s => by
    by_cases hs : s = p r
    · exact h2 r s (hs ▸ hne)
    · exact h1 r s hs
  have h4 := norm_delta r
  rw [← V.norm_map, h3, norm_zero] at h4
  exact zero_ne_one h4

end Coordinates

variable {A B C : Net}

/-- A point pulled back along an isomorphism of defects. -/
def DefectPoint.comap {D D' : BicolouredNet A B} (κ : DefectIso D D')
    (d : DefectPoint D') : DefectPoint D where
  character I := (d.character I).comp (κ.hom I).toStarAlgHom
  white := d.white
  black := d.black
  normal I := (d.normal I).comp (κ.hom I)
  natural {_ J} f x := (congrArg (d.character J) (κ.natural f x)).trans (d.natural f _)
  natural_white {_ I} g x :=
    (congrArg (d.character I) (κ.natural_white g x)).trans (d.natural_white g x)
  natural_black {_ I} g x :=
    (congrArg (d.character I) (κ.natural_black g x)).trans (d.natural_black g x)

/-- Coordinates pulled back along an isomorphism. -/
theorem IsPointDefect.comap {D D' : BicolouredNet A B} {S : Type} {d : S → DefectPoint D'}
    (h : IsPointDefect d) (κ : DefectIso D D') :
    IsPointDefect fun s => (d s).comap κ where
  coordinates I :=
    { normal := fun s => ((d s).comap κ).normal I
      ext := fun hxy => (κ.bijective I).1 ((h.coordinates I).ext hxy)
      exists_eq := fun c C hc => by
        obtain ⟨y, hy⟩ := (h.coordinates I).exists_eq c C hc
        obtain ⟨x, rfl⟩ := (κ.bijective I).2 y
        exact ⟨x, hy⟩ }

section FusionPoints

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C} {S T Y R : Type}

/-- The points `f` of a fusion are the pairs of points of the two defects that agree in the middle,
listed by `p` and `q`. -/
structure AreFusionPoints (φ : BicolouredNet.Fusion D E F) (d : S → DefectPoint D)
    (e : T → DefectPoint E) (p : R → S) (q : R → T) (f : R → DefectPoint F) : Prop where
  /-- They are all points. -/
  isPointDefect : IsPointDefect f
  /-- They restrict to the points of the two defects. -/
  isFusionPoint : ∀ r, IsFusionPoint φ (d (p r)) (e (q r)) (f r)
  /-- The white sides agree. -/
  white : ∀ r, (f r).white = (d (p r)).white
  /-- The black sides agree. -/
  black : ∀ r, (f r).black = (e (q r)).black

/-- **A fusion of defects of functions over a conformal net of functions** consists of the functions
on the fibre product. -/
theorem exists_areFusionPoints (hB : B.IsConformal) {b : Y → NetPoint B} (hb : IsPointNet b)
    (φ : BicolouredNet.Fusion D E F) {d : S → DefectPoint D} (hd : IsPointDefect d)
    {e : T → DefectPoint E} (he : IsPointDefect e) {j : S → Y} {j' : T → Y} {p : R → S} {q : R → T}
    (hj : ∀ s, (d s).black = b (j s)) (hj' : ∀ t, (e t).white = b (j' t))
    (hR : IsFibreProduct j j' p q) : ∃ f, AreFusionPoints φ d e p q f := by
  classical
  obtain ⟨κ, hl, hr⟩ := φ.exists_iso hB (functionFusion hd he hb hj hj' hR (fun _ => rfl)
    fun _ => rfl)
  refine ⟨fun r => (functionPoint (fun r => (d (p r)).white) (fun r => (e (q r)).black) r).comap κ,
    (isPointDefect_functionPoint _ _).comap κ, fun r => ⟨fun I x => ?_, fun I y => ?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  · exact (congrArg (SubsetNet.value r) (hl I x)).trans
      (value_restrictDefect (fun r => d (p r)) _ x r)
  · exact (congrArg (SubsetNet.value r) (hr I y)).trans
      (value_restrictDefect (fun r => e (q r)) _ y r)

/-- Normal characters of a fusion are equal when they agree on both defects. -/
theorem character_eq_of_fusion (φ : BicolouredNet.Fusion D E F) {I : BiInterval}
    {χ χ' : (F.alg I).Elements →⋆ₐ[ℂ] ℂ} (hχ : IsNormalCharacter χ) (hχ' : IsNormalCharacter χ')
    (hl : ∀ x, χ (φ.left I x) = χ' (φ.left I x)) (hr : ∀ y, χ (φ.right I y) = χ' (φ.right I y)) :
    χ = χ' := by
  have h := φ.hom_ext (g := evaluate (fun _ : Unit => χ) fun _ => hχ)
    (g' := evaluate (fun _ : Unit => χ') fun _ => hχ')
    (fun x => isCoordinates_value.ext fun r => by
      rw [value_evaluate, value_evaluate]
      exact hl x)
    fun y => isCoordinates_value.ext fun r => by
      rw [value_evaluate, value_evaluate]
      exact hr y
  refine StarAlgHom.ext fun z => ?_
  have hz := congrArg (fun g => SubsetNet.value () (g z)) h
  simp only [value_evaluate] at hz
  exact hz

end FusionPoints

/-- Two bimodules equivalent to a third one are equivalent. -/
theorem isUnitarilyEquivalent_of_common {M N : VonNeumannAlgCat.{0}} {X Y Z : Bimodule M.alg N.alg}
    (h : X.IsUnitarilyEquivalent Y) (h' : X.IsUnitarilyEquivalent Z) :
    Y.IsUnitarilyEquivalent Z := by
  obtain ⟨U, hl, hr⟩ := h
  obtain ⟨V, hl', hr'⟩ := h'
  refine ⟨U.symm.trans V, fun x v => ?_, fun y v => ?_⟩
  · obtain ⟨v, rfl⟩ := U.surjective v
    simp only [LinearIsometryEquiv.trans_apply, ← hl, U.symm_apply_apply, hl']
  · obtain ⟨v, rfl⟩ := U.surjective v
    simp only [LinearIsometryEquiv.trans_apply, ← hr, U.symm_apply_apply, hr']

/-- An equivalence of the bimodules of two sectors intertwines both halves. -/
theorem exists_halves {D E : BicolouredNet A B} {H H' : Sector D E}
    (h : H.toBimodule.IsUnitarilyEquivalent H'.toBimodule) : ∃ U : H.space ≃ₗᵢ[ℂ] H'.space,
      (∀ x v, U (H.upper _ isUpper_standard x v) = H'.upper _ isUpper_standard x (U v)) ∧
      ∀ y v, U (H.lower _ isLower_standard_reverse y v) =
        H'.lower _ isLower_standard_reverse y (U v) := by
  obtain ⟨U, hl, hr⟩ := h
  refine ⟨U, hl, fun y v => ?_⟩
  obtain ⟨y, rfl⟩ := E.map_flip_surjective standard y
  exact hr y v

section Triangle

variable {X Y S T : Type} {a : X → NetPoint A} (ha : IsPointNet a) {b : Y → NetPoint B}
  (hb : IsPointNet b) {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
  {GF : BicolouredNet B B} {φ : BicolouredNet.Fusion F G FG} {ψ : BicolouredNet.Fusion G F GF}
  {s : S → DefectPoint F} (hs : IsPointDefect s) {t : T → DefectPoint G} (ht : IsPointDefect t)
  {w : S → X} {k : S → Y} {k' : T → Y} {w' : T → X} (hw : ∀ i, (s i).white = a (w i))
  (hk : ∀ i, (s i).black = b (k i)) (hk' : ∀ i, (t i).white = b (k' i))
  (hw' : ∀ i, (t i).black = a (w' i))
  {f : {r : S × T // k r.1 = k' r.2} → DefectPoint FG}
  (hf : AreFusionPoints φ s t (fun r => r.1.1) (fun r => r.1.2) f)
  {g : {r : T × S // w' r.1 = w r.2} → DefectPoint GF}
  (hg : AreFusionPoints ψ t s (fun r => r.1.1) (fun r => r.1.2) g)
  {η : Sector (BicolouredNet.identity B) GF} {ε : Sector FG (BicolouredNet.identity A)}
  {W₁ W₂ : Type} {σ₁ : W₁ → S} {τ₁ : W₁ → T} (hw₁ : ∀ u, w' (τ₁ u) = w (σ₁ u))
  (hk₁ : ∀ u, k (σ₁ u) = k' (τ₁ u)) {σ₂ : W₂ → S} {τ₂ : W₂ → T}
  (hk₂ : ∀ u, k (σ₂ u) = k' (τ₂ u)) (hw₂ : ∀ u, w' (τ₂ u) = w (σ₂ u))

include hk hk' hg in
/-- A unit of functions: the space `ℓ²(W₁)` over pairs of points of the two defects that agree on
both sides. -/
def pointUnit : Sector (BicolouredNet.identity B) GF :=
  pointSector (fun u => (b (k (σ₁ u))).identity) (fun u => g ⟨(τ₁ u, σ₁ u), hw₁ u⟩)
    (fun u => ((hg.white ⟨(τ₁ u, σ₁ u), hw₁ u⟩).trans
      ((hk' _).trans (congrArg b (hk₁ u).symm))).symm)
    fun u => ((hg.black ⟨(τ₁ u, σ₁ u), hw₁ u⟩).trans (hk _)).symm

include hw hw' hf in
/-- A counit of functions. -/
def pointCounit : Sector FG (BicolouredNet.identity A) :=
  pointSector (fun v => f ⟨(σ₂ v, τ₂ v), hk₂ v⟩) (fun v => (a (w (σ₂ v))).identity)
    (fun v => (hf.white ⟨(σ₂ v, τ₂ v), hk₂ v⟩).trans (hw _))
    fun v => (hf.black ⟨(σ₂ v, τ₂ v), hk₂ v⟩).trans ((hw' _).trans (congrArg a (hw₂ v)))

include ha hb hs in
/-- **The triangle identity for functions**: when the unit and the counit consist of functions on
the sets `W₁` and `W₂`, their pairs over one point of `G` are the points of `F`. -/
theorem eq_and_bijective_of_satisfiesTriangle (hA : A.IsConformal) (hB : B.IsConformal)
    (hF : F.IsDefect) (h : BicolouredNet.SatisfiesTriangle φ ψ η ε)
    (hη : η.toBimodule.IsUnitarilyEquivalent (pointUnit hk hk' hg hw₁ hk₁).toBimodule)
    (hε : ε.toBimodule.IsUnitarilyEquivalent (pointCounit hw hw' hf hk₂ hw₂).toBimodule) :
    (∀ r : {r : W₁ × W₂ // τ₁ r.1 = τ₂ r.2}, σ₂ r.1.2 = σ₁ r.1.1) ∧
      Function.Bijective fun r : {r : W₁ × W₂ // τ₁ r.1 = τ₂ r.2} => σ₂ r.1.2 := by
  obtain ⟨X₀, P₀, Q₀, Y₀, fa, fb, fc, fd, α, H, U₁, U₂, V, l, r, hass, hH, hU₁, hU₂, hV, hl, hr,
    hVlr⟩ := h
  -- the points of the four fused defects
  obtain ⟨x, hx⟩ := exists_areFusionPoints hB hb fa hs hb.identity (j := k) (j' := id) (p := id)
    (q := k) hk (fun _ => rfl) ⟨fun _ => rfl, fun i y h => ⟨i, ⟨rfl, h⟩, fun _ h => h.1⟩⟩
  obtain ⟨y, hy⟩ := exists_areFusionPoints hA ha fd ha.identity hs (j := id) (j' := w) (p := w)
    (q := id) (fun _ => rfl) hw ⟨fun _ => rfl, fun i y h => ⟨y, ⟨h.symm, rfl⟩, fun _ h => h.2⟩⟩
  let R := {r : S × T × S // k r.1 = k' r.2.1 ∧ w' r.2.1 = w r.2.2}
  obtain ⟨p, hp⟩ := exists_areFusionPoints hA ha fb hf.isPointDefect hs
    (j := fun r : {r : S × T // k r.1 = k' r.2} => w' r.1.2) (j' := w)
    (p := fun r : R => ⟨(r.1.1, r.1.2.1), r.2.1⟩) (q := fun r => r.1.2.2)
    (fun r => (hf.black r).trans (hw' _)) hw
    ⟨fun r => r.2.2, fun r u h => ⟨⟨(r.1.1, r.1.2, u), r.2, h⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩
  obtain ⟨q, hq⟩ := exists_areFusionPoints hB hb fc hs hg.isPointDefect
    (j := k) (j' := fun r : {r : T × S // w' r.1 = w r.2} => k' r.1.1)
    (p := fun r : R => r.1.1) (q := fun r => ⟨(r.1.2.1, r.1.2.2), r.2.2⟩)
    hk (fun r => (hg.white r).trans (hk' _))
    ⟨fun r => r.2.1, fun s r h => ⟨⟨(s, r.1.1, r.1.2), h, r.2⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩
  -- the associator matches them
  have hα : ∀ r I z, (q r).character I (α.hom I z) = (p r).character I z := fun r I z => by
    refine DFunLike.congr_fun (character_eq_of_fusion fb (((q r).comap α).normal I)
      ((p r).normal I) (fun x => ?_) fun y => ?_) z
    · refine Eq.trans ?_ ((hp.isFusionPoint r).left I x).symm
      refine DFunLike.congr_fun (character_eq_of_fusion φ
        ((((q r).comap α).normal I).comp (fb.left I)) ((f _).normal _) (fun x => ?_) fun y => ?_) x
      · exact (congrArg ((q r).character I) ((hass I).1 x)).trans
          (((hq.isFusionPoint r).left I x).trans
            ((hf.isFusionPoint ⟨(r.1.1, r.1.2.1), r.2.1⟩).left I.leftPart x).symm)
      · exact (congrArg ((q r).character I) ((hass I).2.1 y)).trans
          (((hq.isFusionPoint r).right I _).trans
            (((hg.isFusionPoint ⟨(r.1.2.1, r.1.2.2), r.2.2⟩).left I.rightPart y).trans
              ((hf.isFusionPoint ⟨(r.1.1, r.1.2.1), r.2.1⟩).right I.leftPart y).symm))
    · exact (congrArg ((q r).character I) ((hass I).2.2 y)).trans
        (((hq.isFusionPoint r).right I _).trans
          (((hg.isFusionPoint ⟨(r.1.2.1, r.1.2.2), r.2.2⟩).right I.rightPart y).trans
            ((hp.isFusionPoint r).right I y).symm))
  -- sectors of functions for all the sectors of the triangle
  let i₁ : {r : S × W₁ // k r.1 = k (σ₁ r.2)} → R := fun r =>
    ⟨(r.1.1, τ₁ r.1.2, σ₁ r.1.2), r.2.trans (hk₁ _), hw₁ _⟩
  let i₂ : {r : W₂ × S // w (σ₂ r.1) = w r.2} → R := fun r =>
    ⟨(σ₂ r.1.1, τ₂ r.1.1, r.1.2), hk₂ _, (hw₂ _).trans r.2⟩
  have hτ : ∀ r : {r : W₁ × W₂ // τ₁ r.1 = τ₂ r.2}, k (σ₂ r.1.2) = k (σ₁ r.1.1) ∧
      w (σ₂ r.1.2) = w (σ₁ r.1.1) := fun r =>
    ⟨(hk₂ _).trans ((congrArg k' r.2).symm.trans (hk₁ _).symm),
      (hw₂ _).symm.trans ((congrArg w' r.2).symm.trans (hw₁ _))⟩
  have hxb : ∀ i, (x i).black = b (k i) := hx.black
  have hyw : ∀ i, (y i).white = a (w i) := hy.white
  let H' : Sector F F := pointSector s s (fun _ => rfl) fun _ => rfl
  let M₁ : Sector X₀ Q₀ := pointSector (fun r : {r : S × W₁ // k r.1 = k (σ₁ r.2)} => x r.1.1)
    (fun r => q (i₁ r)) (fun r => (hx.white _).trans (hq.white (i₁ r)).symm)
    fun r => (hxb _).trans ((congrArg b r.2).trans
      ((hq.black (i₁ r)).trans ((hg.black _).trans (hk _))).symm)
  let M₁' : Sector X₀ P₀ := pointSector (fun r : {r : S × W₁ // k r.1 = k (σ₁ r.2)} => x r.1.1)
    (fun r => p (i₁ r)) (fun r => (hx.white _).trans ((hp.white (i₁ r)).trans (hf.white _)).symm)
    fun r => (hxb _).trans ((congrArg b r.2).trans ((hp.black (i₁ r)).trans (hk _)).symm)
  let M₂ : Sector P₀ Y₀ := pointSector (fun r : {r : W₂ × S // w (σ₂ r.1) = w r.2} => p (i₂ r))
    (fun r => y r.1.2)
    (fun r => ((hp.white (i₂ r)).trans ((hf.white _).trans (hw _))).trans
      ((congrArg a r.2).trans (hyw _).symm))
    fun r => (hp.black (i₂ r)).trans (hy.black _).symm
  let M₃ : Sector X₀ Y₀ := pointSector (fun r : {r : W₁ × W₂ // τ₁ r.1 = τ₂ r.2} => x (σ₂ r.1.2))
    (fun r => y (σ₁ r.1.1))
    (fun r => ((hx.white _).trans (hw _)).trans ((congrArg a (hτ r).2).trans (hyw _).symm))
    fun r => (hxb _).trans ((congrArg b (hτ r).1).trans ((hy.black _).trans (hk _)).symm)
  let M₄ : Sector X₀ F := pointSector (fun r : {r : W₁ × W₂ // τ₁ r.1 = τ₂ r.2} => x (σ₂ r.1.2))
    (fun r => s (σ₁ r.1.1))
    (fun r => ((hx.white _).trans (hw _)).trans ((congrArg a (hτ r).2).trans (hw _).symm))
    fun r => (hxb _).trans ((congrArg b (hτ r).1).trans (hk _).symm)
  let L' : Sector Y₀ F := pointSector y s (fun i => (hyw i).trans (hw i).symm) hy.black
  have hM₁ : Sector.IsHorizontalFusion fa fc H' (pointUnit hk hk' hg hw₁ hk₁) M₁ :=
    isHorizontalFusion_pointSector hb (d₁ := s) (e₁ := s) _ _
      (d₂ := fun u => (b (k (σ₁ u))).identity) (e₂ := fun u => g ⟨(τ₁ u, σ₁ u), hw₁ u⟩) _ _ (j := k)
      (j' := fun u => k (σ₁ u)) hk (fun _ => rfl) (isFibreProduct_subtype _ _)
      (fun r => by rw [← r.2]; exact hx.isFusionPoint _) (fun r => hq.isFusionPoint (i₁ r)) _ _
  have hM₂ : Sector.IsHorizontalFusion fb fd (pointCounit hw hw' hf hk₂ hw₂) H' M₂ :=
    isHorizontalFusion_pointSector ha (d₁ := fun v => f ⟨(σ₂ v, τ₂ v), hk₂ v⟩)
      (e₁ := fun v => (a (w (σ₂ v))).identity) _ _ (d₂ := s) (e₂ := s) _ _
      (j := fun v => w (σ₂ v)) (j' := w)
      (fun v => (hf.black _).trans ((hw' _).trans (congrArg a (hw₂ v)))) hw
      (isFibreProduct_subtype _ _) (fun r => hp.isFusionPoint (i₂ r))
      (fun r => by rw [r.2]; exact hy.isFusionPoint _) _ _
  have hM₃ : Sector.IsVerticalFusion M₁' M₂ M₃ := by
    refine isVerticalFusion_of_coordinates hp.isPointDefect (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _) (j := i₁) (j' := i₂)
      (p := fun r => ⟨(σ₂ r.1.2, r.1.1), (hτ r).1⟩) (q := fun r => ⟨(r.1.2, σ₁ r.1.1), (hτ r).2⟩)
      ⟨fun r => Subtype.ext (Prod.ext rfl (Prod.ext r.2 rfl)), fun r₁ r₂ h => ?_⟩ (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    obtain ⟨⟨i, u⟩, hi⟩ := r₁
    obtain ⟨⟨v, l⟩, hl⟩ := r₂
    obtain rfl : i = σ₂ v := congrArg (fun r : R => r.1.1) h
    obtain rfl : σ₁ u = l := congrArg (fun r : R => r.1.2.2) h
    exact ⟨⟨(u, v), congrArg (fun r : R => r.1.2.1) h⟩, ⟨rfl, rfl⟩, fun z hz => Subtype.ext
      (Prod.ext (congrArg (fun r : {r : S × W₁ // k r.1 = k (σ₁ r.2)} => r.1.2) hz.1)
        (congrArg (fun r : {r : W₂ × S // w (σ₂ r.1) = w r.2} => r.1.1) hz.2))⟩
  have hM₄ : Sector.IsVerticalFusion M₃ L' M₄ :=
    isVerticalFusion_of_coordinates hy.isPointDefect (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _)
      (j := fun r : {r : W₁ × W₂ // τ₁ r.1 = τ₂ r.2} => σ₁ r.1.1) (j' := id) (p := id)
      (q := fun r => σ₁ r.1.1) ⟨fun _ => rfl, fun r i h => ⟨r, ⟨rfl, h⟩, fun _ h => h.1⟩⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  -- they agree with the given ones
  obtain ⟨VH, hH₁, hH₂⟩ := hH.exists_unitary_halves (isVacuum_pointSector hs)
  obtain ⟨Vη, hη₁, hη₂⟩ := exists_halves hη
  obtain ⟨Vε, hε₁, hε₂⟩ := exists_halves hε
  obtain ⟨V₁, hV₁, hV₁'⟩ := hU₁.exists_unitary_relabel hB hM₁ (.refl X₀) (fun _ => rfl)
    (fun _ => rfl) (.refl Q₀) (fun _ => rfl) (fun _ => rfl) VH hH₁ hH₂ Vη hη₁ hη₂
  obtain ⟨V₂, hV₂, hV₂'⟩ := hU₂.exists_unitary_relabel hA hM₂ (.refl P₀) (fun _ => rfl)
    (fun _ => rfl) (.refl Y₀) (fun _ => rfl) (fun _ => rfl) Vε hε₁ hε₂ VH hH₁ hH₂
  obtain ⟨V₃, hV₃, hV₃'⟩ := hV.exists_unitary_relabel hM₃ (.id _) (.id _) Function.bijective_id
    (.id _) V₁ hV₁ (fun z v => by
      rw [Sector.congrLower_toBimodule_right]
      refine (hV₁' (α.hom _ z) v).trans (congrArg
        (fun A : GroupL2 _ →L[ℂ] GroupL2 _ => A (V₁ v)) (multiply_congr fun r => ?_))
      exact ((q (i₁ r)).natural _ _).trans ((hα _ _ z).trans ((p (i₁ r)).natural _ _).symm))
    V₂ hV₂ hV₂'
  obtain ⟨V₄, hV₄, hV₄'⟩ := hl.isUnitarilyEquivalent hA.toSatisfiesAxioms hF
    (isLeftIdentity_pointSector hs (fun i => by rw [hw]; exact hy.isFusionPoint i) _ _)
  obtain ⟨V₅, hV₅, hV₅'⟩ := hVlr.exists_unitary_relabel hM₄ (.id _) (.id _) Function.bijective_id
    (.id _) V₃ hV₃ hV₃' V₄ hV₄ hV₄'
  obtain ⟨h₁, h₂⟩ := BimoduleCoordinates.eq_and_bijective (pointCoordinates _ _ _ _)
    (pointCoordinates _ _ _ _) (isUnitarilyEquivalent_of_common
      (⟨V₅, hV₅, hV₅'⟩ : r.toBimodule.IsUnitarilyEquivalent M₄.toBimodule)
      (hr.isUnitarilyEquivalent hB.toSatisfiesAxioms hF
        (isRightIdentity_pointSector hs (fun i => by rw [hk]; exact hx.isFusionPoint i) hx.white
          fun i => (hxb i).trans (hk i).symm)))
    (hx.isPointDefect.coordinates _) (hs.coordinates _) rfl rfl
    (p := fun r => σ₂ r.1.2) (q := fun r => σ₁ r.1.1) (fun _ => rfl) fun _ => rfl
  exact ⟨fun r => congrFun h₁ r, h₂⟩

include ha hb ht in
/-- **The other triangle identity for functions**: the pairs over one point of `F` are the points of
`G`. -/
theorem eq_and_bijective_of_satisfiesTriangle' (hA : A.IsConformal) (hB : B.IsConformal)
    (hG : G.IsDefect) (h : BicolouredNet.SatisfiesTriangle' φ ψ η ε)
    (hη : η.toBimodule.IsUnitarilyEquivalent (pointUnit hk hk' hg hw₁ hk₁).toBimodule)
    (hε : ε.toBimodule.IsUnitarilyEquivalent (pointCounit hw hw' hf hk₂ hw₂).toBimodule) :
    (∀ r : {r : W₁ × W₂ // σ₁ r.1 = σ₂ r.2}, τ₂ r.1.2 = τ₁ r.1.1) ∧
      Function.Bijective fun r : {r : W₁ × W₂ // σ₁ r.1 = σ₂ r.2} => τ₂ r.1.2 := by
  obtain ⟨X₀, P₀, Q₀, Y₀, fa, fb, fc, fd, α, H, U₁, U₂, V, l, r, hass, hH, hU₁, hU₂, hV, hl, hr,
    hVrl⟩ := h
  -- the points of the four fused defects
  obtain ⟨x, hx⟩ := exists_areFusionPoints hB hb fa hb.identity ht (j := id) (j' := k') (p := k')
    (q := id) (fun _ => rfl) hk' ⟨fun _ => rfl, fun y i h => ⟨i, ⟨h.symm, rfl⟩, fun _ h => h.2⟩⟩
  obtain ⟨y, hy⟩ := exists_areFusionPoints hA ha fd ht ha.identity (j := w') (j' := id) (p := id)
    (q := w') hw' (fun _ => rfl) ⟨fun _ => rfl, fun i y h => ⟨i, ⟨rfl, h⟩, fun _ h => h.1⟩⟩
  let R := {r : T × S × T // w' r.1 = w r.2.1 ∧ k r.2.1 = k' r.2.2}
  obtain ⟨p, hp⟩ := exists_areFusionPoints hB hb fb hg.isPointDefect ht
    (j := fun r : {r : T × S // w' r.1 = w r.2} => k r.1.2) (j' := k')
    (p := fun r : R => ⟨(r.1.1, r.1.2.1), r.2.1⟩) (q := fun r => r.1.2.2)
    (fun r => (hg.black r).trans (hk _)) hk'
    ⟨fun r => r.2.2, fun r u h => ⟨⟨(r.1.1, r.1.2, u), r.2, h⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩
  obtain ⟨q, hq⟩ := exists_areFusionPoints hA ha fc ht hf.isPointDefect
    (j := w') (j' := fun r : {r : S × T // k r.1 = k' r.2} => w r.1.1)
    (p := fun r : R => r.1.1) (q := fun r => ⟨(r.1.2.1, r.1.2.2), r.2.2⟩)
    hw' (fun r => (hf.white r).trans (hw _))
    ⟨fun r => r.2.1, fun s r h => ⟨⟨(s, r.1.1, r.1.2), h, r.2⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩
  -- the associator matches them
  have hα : ∀ r I z, (q r).character I (α.hom I z) = (p r).character I z := fun r I z => by
    refine DFunLike.congr_fun (character_eq_of_fusion fb (((q r).comap α).normal I)
      ((p r).normal I) (fun x => ?_) fun y => ?_) z
    · refine Eq.trans ?_ ((hp.isFusionPoint r).left I x).symm
      refine DFunLike.congr_fun (character_eq_of_fusion ψ
        ((((q r).comap α).normal I).comp (fb.left I)) ((g _).normal _) (fun x => ?_) fun y => ?_) x
      · exact (congrArg ((q r).character I) ((hass I).1 x)).trans
          (((hq.isFusionPoint r).left I x).trans
            ((hg.isFusionPoint ⟨(r.1.1, r.1.2.1), r.2.1⟩).left I.leftPart x).symm)
      · exact (congrArg ((q r).character I) ((hass I).2.1 y)).trans
          (((hq.isFusionPoint r).right I _).trans
            (((hf.isFusionPoint ⟨(r.1.2.1, r.1.2.2), r.2.2⟩).left I.rightPart y).trans
              ((hg.isFusionPoint ⟨(r.1.1, r.1.2.1), r.2.1⟩).right I.leftPart y).symm))
    · exact (congrArg ((q r).character I) ((hass I).2.2 y)).trans
        (((hq.isFusionPoint r).right I _).trans
          (((hf.isFusionPoint ⟨(r.1.2.1, r.1.2.2), r.2.2⟩).right I.rightPart y).trans
            ((hp.isFusionPoint r).right I y).symm))
  -- sectors of functions for all the sectors of the triangle
  let i₁ : {r : W₁ × T // k (σ₁ r.1) = k' r.2} → R := fun r =>
    ⟨(τ₁ r.1.1, σ₁ r.1.1, r.1.2), hw₁ _, r.2⟩
  let i₂ : {r : T × W₂ // w' r.1 = w (σ₂ r.2)} → R := fun r =>
    ⟨(r.1.1, σ₂ r.1.2, τ₂ r.1.2), r.2, hk₂ _⟩
  have hσ : ∀ r : {r : W₁ × W₂ // σ₁ r.1 = σ₂ r.2}, k' (τ₂ r.1.2) = k' (τ₁ r.1.1) ∧
      w' (τ₂ r.1.2) = w' (τ₁ r.1.1) := fun r =>
    ⟨(hk₂ _).symm.trans ((congrArg k r.2).symm.trans (hk₁ _)),
      (hw₂ _).trans ((congrArg w r.2).symm.trans (hw₁ _).symm)⟩
  have hxw : ∀ i, (x i).white = b (k' i) := hx.white
  have hyb : ∀ i, (y i).black = a (w' i) := hy.black
  let H' : Sector G G := pointSector t t (fun _ => rfl) fun _ => rfl
  let M₁ : Sector X₀ P₀ := pointSector (fun r : {r : W₁ × T // k (σ₁ r.1) = k' r.2} => x r.1.2)
    (fun r => p (i₁ r))
    (fun r => (hxw _).trans ((congrArg b (r.2.symm.trans (hk₁ _))).trans
      ((hp.white (i₁ r)).trans ((hg.white _).trans (hk' _))).symm))
    fun r => (hx.black _).trans (hp.black (i₁ r)).symm
  let M₂ : Sector Q₀ Y₀ := pointSector (fun r : {r : T × W₂ // w' r.1 = w (σ₂ r.2)} => q (i₂ r))
    (fun r => y r.1.1) (fun r => (hq.white (i₂ r)).trans (hy.white _).symm)
    fun r => ((hq.black (i₂ r)).trans ((hf.black _).trans (hw' _))).trans
      ((congrArg a ((hw₂ _).trans r.2.symm)).trans (hyb _).symm)
  let M₂' : Sector P₀ Y₀ := pointSector (fun r : {r : T × W₂ // w' r.1 = w (σ₂ r.2)} => p (i₂ r))
    (fun r => y r.1.1)
    (fun r => ((hp.white (i₂ r)).trans (hg.white _)).trans (hy.white _).symm)
    fun r => ((hp.black (i₂ r)).trans (hw' _)).trans
      ((congrArg a ((hw₂ _).trans r.2.symm)).trans (hyb _).symm)
  let M₃ : Sector X₀ Y₀ := pointSector (fun r : {r : W₁ × W₂ // σ₁ r.1 = σ₂ r.2} => x (τ₂ r.1.2))
    (fun r => y (τ₁ r.1.1))
    (fun r => (hxw _).trans ((congrArg b (hσ r).1).trans ((hy.white _).trans (hk' _)).symm))
    fun r => ((hx.black _).trans (hw' _)).trans ((congrArg a (hσ r).2).trans (hyb _).symm)
  let M₄ : Sector X₀ G := pointSector (fun r : {r : W₁ × W₂ // σ₁ r.1 = σ₂ r.2} => x (τ₂ r.1.2))
    (fun r => t (τ₁ r.1.1))
    (fun r => (hxw _).trans ((congrArg b (hσ r).1).trans (hk' _).symm))
    fun r => ((hx.black _).trans (hw' _)).trans ((congrArg a (hσ r).2).trans (hw' _).symm)
  let R' : Sector Y₀ G := pointSector y t hy.white fun i => (hyb i).trans (hw' i).symm
  have hM₁ : Sector.IsHorizontalFusion fa fb (pointUnit hk hk' hg hw₁ hk₁) H' M₁ :=
    isHorizontalFusion_pointSector hb (d₁ := fun u => (b (k (σ₁ u))).identity)
      (e₁ := fun u => g ⟨(τ₁ u, σ₁ u), hw₁ u⟩) _ _ (d₂ := t) (e₂ := t) _ _
      (j := fun u => k (σ₁ u)) (j' := k') (fun _ => rfl) hk' (isFibreProduct_subtype _ _)
      (fun r => by rw [r.2]; exact hx.isFusionPoint _) (fun r => hp.isFusionPoint (i₁ r)) _ _
  have hM₂ : Sector.IsHorizontalFusion fc fd H' (pointCounit hw hw' hf hk₂ hw₂) M₂ :=
    isHorizontalFusion_pointSector ha (d₁ := t) (e₁ := t) _ _
      (d₂ := fun v => f ⟨(σ₂ v, τ₂ v), hk₂ v⟩) (e₂ := fun v => (a (w (σ₂ v))).identity) _ _
      (j := w') (j' := fun v => w (σ₂ v)) hw' (fun v => (hf.white _).trans (hw _))
      (isFibreProduct_subtype _ _) (fun r => hq.isFusionPoint (i₂ r))
      (fun r => by rw [← r.2]; exact hy.isFusionPoint _) _ _
  have hM₃ : Sector.IsVerticalFusion M₁ M₂' M₃ := by
    refine isVerticalFusion_of_coordinates hp.isPointDefect (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _) (j := i₁) (j' := i₂)
      (p := fun r => ⟨(r.1.1, τ₂ r.1.2), (hk₁ _).trans (hσ r).1.symm⟩)
      (q := fun r => ⟨(τ₁ r.1.1, r.1.2), (hσ r).2.symm.trans (hw₂ _)⟩)
      ⟨fun r => Subtype.ext (Prod.ext rfl (Prod.ext r.2 rfl)), fun r₁ r₂ h => ?_⟩ (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    obtain ⟨⟨u, i⟩, hi⟩ := r₁
    obtain ⟨⟨l, v⟩, hl⟩ := r₂
    obtain rfl : τ₁ u = l := congrArg (fun r : R => r.1.1) h
    obtain rfl : i = τ₂ v := congrArg (fun r : R => r.1.2.2) h
    exact ⟨⟨(u, v), congrArg (fun r : R => r.1.2.1) h⟩, ⟨rfl, rfl⟩, fun z hz => Subtype.ext
      (Prod.ext (congrArg (fun r : {r : W₁ × T // k (σ₁ r.1) = k' r.2} => r.1.1) hz.1)
        (congrArg (fun r : {r : T × W₂ // w' r.1 = w (σ₂ r.2)} => r.1.2) hz.2))⟩
  have hM₄ : Sector.IsVerticalFusion M₃ R' M₄ :=
    isVerticalFusion_of_coordinates hy.isPointDefect (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _)
      (j := fun r : {r : W₁ × W₂ // σ₁ r.1 = σ₂ r.2} => τ₁ r.1.1) (j' := id) (p := id)
      (q := fun r => τ₁ r.1.1) ⟨fun _ => rfl, fun r i h => ⟨r, ⟨rfl, h⟩, fun _ h => h.1⟩⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  -- they agree with the given ones
  obtain ⟨VH, hH₁, hH₂⟩ := hH.exists_unitary_halves (isVacuum_pointSector ht)
  obtain ⟨Vη, hη₁, hη₂⟩ := exists_halves hη
  obtain ⟨Vε, hε₁, hε₂⟩ := exists_halves hε
  obtain ⟨V₁, hV₁, hV₁'⟩ := hU₁.exists_unitary_relabel hB hM₁ (.refl X₀) (fun _ => rfl)
    (fun _ => rfl) (.refl P₀) (fun _ => rfl) (fun _ => rfl) Vη hη₁ hη₂ VH hH₁ hH₂
  obtain ⟨V₂, hV₂, hV₂'⟩ := hU₂.exists_unitary_relabel hA hM₂ (.refl Q₀) (fun _ => rfl)
    (fun _ => rfl) (.refl Y₀) (fun _ => rfl) (fun _ => rfl) VH hH₁ hH₂ Vε hε₁ hε₂
  obtain ⟨V₃, hV₃, hV₃'⟩ := hV.exists_unitary_relabel hM₃ (.id _) (.id _) Function.bijective_id
    (.id _) V₁ hV₁ hV₁' V₂ (fun z v => (hV₂ (α.hom _ z) v).trans (congrArg
      (fun A : GroupL2 _ →L[ℂ] GroupL2 _ => A (V₂ v)) (multiply_congr fun r => hα _ _ z))) hV₂'
  obtain ⟨V₄, hV₄, hV₄'⟩ := hr.isUnitarilyEquivalent hA.toSatisfiesAxioms hG
    (isRightIdentity_pointSector ht (fun i => by rw [hw']; exact hy.isFusionPoint i) _ _)
  obtain ⟨V₅, hV₅, hV₅'⟩ := hVrl.exists_unitary_relabel hM₄ (.id _) (.id _) Function.bijective_id
    (.id _) V₃ hV₃ hV₃' V₄ hV₄ hV₄'
  obtain ⟨h₁, h₂⟩ := BimoduleCoordinates.eq_and_bijective (pointCoordinates _ _ _ _)
    (pointCoordinates _ _ _ _) (isUnitarilyEquivalent_of_common
      (⟨V₅, hV₅, hV₅'⟩ : l.toBimodule.IsUnitarilyEquivalent M₄.toBimodule)
      (hl.isUnitarilyEquivalent hB.toSatisfiesAxioms hG
        (isLeftIdentity_pointSector ht (fun i => by rw [hk']; exact hx.isFusionPoint i)
          (fun i => (hxw i).trans (hk' i).symm) hx.black)))
    (hx.isPointDefect.coordinates _) (ht.coordinates _) rfl rfl
    (p := fun r => τ₂ r.1.2) (q := fun r => τ₁ r.1.1) (fun _ => rfl) fun _ => rfl
  exact ⟨fun r => congrFun h₁ r, h₂⟩

end Triangle

end FurtherNotions.ConformalNets
