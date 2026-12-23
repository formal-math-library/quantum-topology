/-
The Chern classes of torus bundles over products of moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ProductBundle
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundle

/-!
# The equivariant Euler class of a torus bundle

Let a torus act on a vector bundle over a product of moduli spaces of stable curves.  For every
weight `w` the vectors of this weight form a complex vector bundle `B_w` over the orbifold.  The
equivariant Euler class is the product over the weights of `∑ c_j(B_w) w ^ (r_w - j)`, where `r_w`
is the rank of `B_w`.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle.Total`: families of curves with a vector, up to isomorphism.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.exists_isChernClasses`.
-/

open Finset StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- The scalars act on a curve bundle of weights one by multiplication. -/
theorem CurveBundle.dilate_eq_smul {g n : ℕ} {ι : Type} (V : CurveBundle g n fun _ : ι => 1)
    (C : StableNodalCurve g n) (t : ℂ) (v : V.fibre C) : V.dilate C t v = t • v := by
  obtain ⟨F, f, P, r, hN, -⟩ := exists_coverDiscs C 0
  obtain ⟨e, he, -⟩ := F.exists_iso_curveFamily_zero ⟨f, P, r, hN⟩
  refine (V.map e he).injective ((V.frame F ⟨f, P, r, hN⟩ 0).injective (funext fun i => ?_))
  rw [V.map_dilate, V.frame_dilate, map_smul, map_smul, pow_one]
  rfl

namespace FixedMaps.TorusBundle

variable {V : Type} {g n : V → ℕ} (B : TorusBundle g n)

/-- Families of curves with a vector, up to isomorphisms of the curves. -/
instance setoid : Setoid (Σ C, B.fibre C) where
  r x y := ∃ e : ∀ v, RiemannSurface.Biholomorph (x.1 v).carrier (y.1 v).carrier,
    ∃ he : ∀ v, IsNodalIso (x.1 v) (y.1 v) (e v), B.map e he x.2 = y.2
  iseqv := ⟨fun x => ⟨fun v => biholRefl (x.1 v).carrier, fun v => isNodalIso_refl (x.1 v),
      funext fun i => (B.bundle i).map_refl _ (x.2 i)⟩,
    fun ⟨e, he, h⟩ => ⟨fun v => biholSymm (e v), fun v => (he v).symm, by
      rw [← h]
      exact funext fun i => (B.bundle i).map_symm_map (he _) _⟩,
    fun ⟨e, he, h⟩ ⟨e', he', h'⟩ => ⟨fun v => biholTrans (e v) (e' v),
      fun v => (he v).trans (he' v), by
        rw [← h', ← h]
        exact funext fun i => (B.bundle i).map_trans _ _ (he _) (he' _) _⟩⟩

/-- The **total space** of a torus bundle: families of curves with a vector, up to isomorphism. -/
def Total : Type 1 :=
  Quotient B.setoid

variable {B} in
/-- A vector, up to isomorphism. -/
def Total.mk {C : ∀ v, StableNodalCurve (g v) (n v)} (x : B.fibre C) : B.Total :=
  Quotient.mk _ ⟨C, x⟩

/-- The sum of the summands from the factor `v`. -/
def part (v : V) : CurveBundle (g v) (n v) fun _ : Σ i : {i // B.vertex i = v}, B.coord i => 1 :=
  .pi fun i : {i // B.vertex i = v} => i.2 ▸ B.bundle i

variable {B} {i : B.index} {v : V} (h : B.vertex i = v) {C C' : ∀ v, StableNodalCurve (g v) (n v)}

/-- The vectors of a summand, as those of the curve of its factor. -/
def toPart : (B.bundle i).fibre (C (B.vertex i)) ≃ₗ[ℂ]
    (h ▸ B.bundle i : CurveBundle (g v) (n v) fun _ : B.coord i => 1).fibre (C v) := by
  subst h
  exact .refl ℂ _

theorem toPart_map (e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier)
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) (x : (B.bundle i).fibre (C (B.vertex i))) :
    toPart h ((B.bundle i).map (e (B.vertex i)) (he (B.vertex i)) x) =
      (h ▸ B.bundle i : CurveBundle (g v) (n v) fun _ : B.coord i => 1).map (e v) (he v)
        (toPart h x) := by
  subst h
  rfl

variable (B)

/-- The parts of a vector from the factors. -/
def parts (x : B.Total) (v : V) : (B.part v).Total :=
  Quotient.liftOn x (fun x => CurveBundle.Total.mk (V := B.part v)
    fun i : {i // B.vertex i = v} => toPart i.2 (x.2 i)) fun x y ⟨e, he, h⟩ =>
      CurveBundle.Total.mk_eq_mk_iff.2 ⟨e v, he v, funext fun i => by
        rw [← h]
        exact (toPart_map i.2 e he _).symm⟩

/-- The parts of a vector are given. -/
theorem parts_mk (s : ∀ v, (B.part v).fibre (C v)) (v : V) :
    B.parts (.mk fun i => s (B.vertex i) ⟨i, rfl⟩) v = CurveBundle.Total.mk (s v) := by
  refine congrArg (CurveBundle.Total.mk (V := B.part v)) (funext fun i => ?_)
  obtain ⟨i, rfl⟩ := i
  rfl

/-- A vector consists of its parts. -/
theorem bijective_parts : Function.Bijective B.parts := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · refine Quotient.inductionOn₂ x y fun ⟨C, b⟩ ⟨C', b'⟩ h => ?_
    choose e he h using fun v => CurveBundle.Total.mk_eq_mk_iff.1 (congrFun h v)
    exact Quotient.sound ⟨e, he, funext fun i => (congrFun (h (B.vertex i)) ⟨i, rfl⟩ :)⟩
  · choose C s h using fun v => CurveBundle.Total.exists_mk (x v)
    exact ⟨_, funext fun v => (B.parts_mk s v).trans (h v)⟩

/-- Vectors are near each other when their parts from all factors are. -/
instance : TopologicalSpace B.Total :=
  .induced B.parts inferInstance

/-- The total space as the product of those of the factors. -/
def partsHomeomorph : B.Total ≃ₜ ∀ v, (B.part v).Total :=
  (Equiv.ofBijective B.parts B.bijective_parts).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The action of the scalars. -/
instance : MulAction ℂ B.Total where
  smul a := Quotient.map (fun x => ⟨x.1, a • x.2⟩) fun _ _ ⟨e, he, h⟩ =>
    ⟨e, he, by rw [← h, map_smul]⟩
  one_smul x := Quotient.inductionOn x fun x => congrArg (Quotient.mk B.setoid)
    (Sigma.ext rfl (heq_of_eq (one_smul ℂ x.2)))
  mul_smul a b x := Quotient.inductionOn x fun x => congrArg (Quotient.mk B.setoid)
    (Sigma.ext rfl (heq_of_eq (mul_smul a b x.2)))

theorem parts_smul (a : ℂ) (x : B.Total) (v : V) : B.parts (a • x) v = a • B.parts x v := by
  refine Quotient.inductionOn x fun x => congrArg (CurveBundle.Total.mk (V := B.part v)) ?_
  rw [CurveBundle.dilate_eq_smul]
  exact funext fun i => map_smul (toPart i.2) a (x.2 i)

/-- The projection to the product of the moduli spaces. -/
def proj : C(B.Total, ∀ v, Moduli (g v) (n v)) where
  toFun x := Quotient.liftOn x (fun x v => .mk (x.1 v)) fun _ _ ⟨e, he, _⟩ =>
    funext fun v => StableMappingClass.Moduli.mk_eq_mk_iff.2 ⟨e v, he v⟩
  continuous_toFun := by
    convert (continuous_pi fun v => (B.part v).continuous_proj.comp (continuous_apply v)).comp
      B.partsHomeomorph.continuous using 1
    exact funext fun x => Quotient.inductionOn x fun x => rfl

/-- The rank. -/
def rank : ℕ :=
  ∑ i, Fintype.card (B.coord i)

theorem finrank_fibre (C : ∀ v, StableNodalCurve (g v) (n v)) :
    Module.finrank ℂ (B.fibre C) = B.rank := by
  choose F f P r hN _ using fun v => exists_coverDiscs (C v) 0
  choose e he _ using fun v => (F v).exists_iso_curveFamily_zero ⟨f v, P v, r v, hN v⟩
  have E : B.fibre C ≃ₗ[ℂ] ∀ i, B.coord i → ℂ := .piCongrRight fun i =>
    (B.bundle i).map (e _) (he _) ≪≫ₗ (B.bundle i).frame (F _) ⟨_, _, _, hN _⟩ 0
  rw [E.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card]
  rfl

variable (hg : ∀ v, 2 < 2 * g v + n v)

/-- The equivariant Euler class is the product over the weights of those of their summands. -/
theorem eulerClass_eq_prod {S : Finset ℂ} (hS : ∀ i, B.weight i ∈ S) :
    B.eulerClass hg = ∏ w ∈ S, (B.restrict fun i => B.weight i = w).eulerClass hg := by
  classical
  rw [eulerClass, ← prod_fiberwise_of_maps_to (g := B.weight) (t := S) fun i _ => hS i]
  refine prod_congr rfl fun w _ => ?_
  have := Fintype.ofFinite {i // B.weight i = w}
  exact prod_subtype _ (by simp) _

variable [Fintype V]

/-- The equivariant Euler class of a bundle on which the torus acts with one weight. -/
theorem exists_isChernClasses_of_weight {w : ℂ} (hw : ∀ i, B.weight i = w) :
    ∃ c : ℕ → evenRing (∀ v, Moduli (g v) (n v)),
      (∀ c', IsChernClasses B.proj B.rank c' ↔ ∀ j, c' j = c j) ∧
        B.eulerClass hg = ∑ j ∈ range (B.rank + 1), w ^ (B.rank - j) • c j := by
  classical
  have hr : ∑ v, Fintype.card (Σ i : {i // B.vertex i = v}, B.coord i) = B.rank := by
    simp only [Fintype.card_sigma]
    exact Fintype.sum_fiberwise B.vertex fun i => Fintype.card (B.coord i)
  obtain ⟨c, hc, h⟩ := exists_isChernClasses_pi B.part hg B.partsHomeomorph B.parts_smul
    (p := B.proj) fun x v => Quotient.inductionOn x fun x => rfl
  rw [hr] at hc h
  refine ⟨c, hc, Eq.trans ?_ (h w).symm⟩
  rw [eulerClass, ← Fintype.prod_fiberwise B.vertex]
  refine prod_congr rfl fun v _ => ?_
  rw [part, CurveBundle.eulerAt_pi, map_prod]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨i, rfl⟩ := i
  rw [hw]

/-- **The equivariant Euler class of a torus bundle.**  For every weight `w` the vectors on which
the torus acts with this weight form a complex vector bundle over the orbifold, with Chern classes
`c_j` and a rank `r`.  The Euler class is the product over the weights of the
`∑ c_j w ^ (r - j)`. -/
theorem exists_isChernClasses : ∃ c : ℂ → ℕ → evenRing (∀ v, Moduli (g v) (n v)),
    (∀ w, IsChernClasses (B.restrict fun i => B.weight i = w).proj
      (B.restrict fun i => B.weight i = w).rank fun j => c w j) ∧
    B.eulerClass hg = ∏ w ∈ univ.image B.weight,
      ∑ j ∈ range ((B.restrict fun i => B.weight i = w).rank + 1),
        w ^ ((B.restrict fun i => B.weight i = w).rank - j) • c w j := by
  choose c hc h using fun w => (B.restrict fun i => B.weight i = w).exists_isChernClasses_of_weight
    hg (w := w) fun i => i.2
  refine ⟨c, fun w => (hc w _).2 fun _ => rfl, ?_⟩
  simp only [← h]
  exact B.eulerClass_eq_prod hg fun i => mem_image_of_mem _ (mem_univ i)

end FixedMaps.TorusBundle

end GromovWitten
