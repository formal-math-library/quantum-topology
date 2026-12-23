/-
One orbit of characteristic isotropic vectors.
-/
import Canon.Lemmas.HandleCalculus.Forms.IsotropicTransvection

/-!
# One orbit of characteristic isotropic vectors

In an odd unimodular lattice with a hyperbolic pair `u`, `w`, two isotropic characteristic
vectors orthogonal to the pair, each of which pairs to one with some vector, differ by Eichler
transvections along `u` and `w`, after at most one reflection in a vector of square `±1`.

## Main results

* `HandleCalculus.exists_generated_apply_eq`: the two vectors correspond.
-/

namespace HandleCalculus

variable {V : Type*} [AddCommGroup V] {B : LinearMap.BilinForm ℤ V}

/-- The reflection in a vector `q` of square `ε`, as a linear map. -/
def reflectMap (B : LinearMap.BilinForm ℤ V) (q : V) (ε : ℤ) : V →ₗ[ℤ] V :=
  LinearMap.id - (2 * ε) • (B.flip q).smulRight q

/-- The value of a reflection. -/
theorem reflectMap_apply (B : LinearMap.BilinForm ℤ V) (q : V) (ε : ℤ) (y : V) :
    reflectMap B q ε y = y - (2 * ε * B y q) • q := by
  simp [reflectMap]
  module

variable {u w : V} {G : (V →ₗ[ℤ] V) → Prop}

/-- The step by transvections alone, when the half difference has even square. -/
private theorem exists_generated_of_even (hB : B.IsSymm) (hu : B u u = 0) (hw : B w w = 0)
    (huw : B u w = 1) (hG : ∀ a b, G a → G b → G (a ∘ₗ b))
    (hGu : ∀ x k, B x u = 0 → B x w = 0 → B x x = 2 * k → G (eichlerMap B u x k))
    (hGw : ∀ x k, B x u = 0 → B x w = 0 → B x x = 2 * k → G (eichlerMap B w x k))
    {f e z z' : V} (hfu : B f u = 0) (hfw : B f w = 0) (heu : B e u = 0) (hew : B e w = 0)
    (he : Even (B e e)) (hsq : B (f + (2 : ℤ) • e) (f + (2 : ℤ) • e) = B f f)
    (hz : B f z = 1) (hz' : B (f + (2 : ℤ) • e) z' = 1) :
    ∃ g, G g ∧ g f = f + (2 : ℤ) • e := by
  have hwu : B w u = 1 := by rw [hB.eq]; exact huw
  obtain ⟨m, hm⟩ := he
  -- partners orthogonal to the pair
  let p : V → V := fun y => (2 : ℤ) • (y - B y w • u - B y u • w)
  have hpu : ∀ y, B (p y) u = 0 := fun y => by simp [p, hu, hwu]
  have hpw : ∀ y, B (p y) w = 0 := fun y => by simp [p, hw, huw]
  have hp : ∀ v y, B v u = 0 → B v w = 0 → B v y = 1 → B v (p y) = 2 := fun v y h1 h2 h3 => by
    simp [p, h1, h2, h3]
  have heven : ∀ y, ∃ k, B (p y) (p y) = 2 * k := fun y =>
    ⟨2 * B (y - B y w • u - B y u • w) (y - B y w • u - B y u • w), by
      simp only [p, map_smul, LinearMap.smul_apply, smul_eq_mul]⟩
  obtain ⟨k, hk⟩ := heven z
  obtain ⟨l, hl⟩ := heven z'
  have hfu' : B (f + (2 : ℤ) • e) u = 0 := by simp [hfu, heu]
  have hfw' : B (f + (2 : ℤ) • e) w = 0 := by simp [hfw, hew]
  have hyy : B (-p z') (-p z') = 2 * l := by simpa using hl
  have hee : B (-e) (-e) = 2 * m := by simp [hm]; ring
  have hyu : B (-p z') u = 0 := by simp [hpu]
  have key := eichler_eichler_eichler_eq hB hu hw huw hfu hfw (hpu z) hk (hp f z hfu hfw hz)
    (show B (-e) w = 0 by simp [hew]) hee heu hsq hyu hyy (hp _ z' hfu' hfw' hz')
  refine ⟨eichlerMap B u (-p z') l ∘ₗ eichlerMap B w (-e) m ∘ₗ eichlerMap B u (p z) k,
    hG _ _ (hGu _ _ hyu (by simp [hpw]) hyy) (hG _ _ (hGw _ _ (by simp [heu]) (by simp [hew]) hee)
      (hGu _ _ (hpu z) (hpw z) hk)), ?_⟩
  simpa only [LinearMap.comp_apply, eichler_apply, eichlerMap_apply] using key

/-- **One orbit of characteristic isotropic vectors.**  Let `G` be closed under composition and
contain the transvections along a hyperbolic pair `u`, `w` by vectors of even square orthogonal
to it, and the reflection in a vector `q` of square `±1` orthogonal to it.  Then it carries `f`
to `f'` when both are isotropic, characteristic, orthogonal to the pair, congruent modulo two and
pair to one with some vector. -/
theorem exists_generated_apply_eq (hB : B.IsSymm) (hu : B u u = 0) (hw : B w w = 0)
    (huw : B u w = 1) (hG : ∀ a b, G a → G b → G (a ∘ₗ b))
    (hGu : ∀ x k, B x u = 0 → B x w = 0 → B x x = 2 * k → G (eichlerMap B u x k))
    (hGw : ∀ x k, B x u = 0 → B x w = 0 → B x x = 2 * k → G (eichlerMap B w x k))
    {q : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hq : B q q = ε) (hqu : B q u = 0) (hqw : B q w = 0)
    (hGq : G (reflectMap B q ε)) {f f' e z z' : V} (hf : B f f = 0) (hf' : B f' f' = 0)
    (hfu : B f u = 0) (hfw : B f w = 0) (hfu' : B f' u = 0) (hfw' : B f' w = 0)
    (hchar : Odd (B f q)) (hfe : f' = f + (2 : ℤ) • e) (hz : B f z = 1) (hz' : B f' z' = 1) :
    ∃ g, G g ∧ g f = f' := by
  have heu : B e u = 0 := by simpa [hfe, hfu] using hfu'
  have hew : B e w = 0 := by simpa [hfe, hfw] using hfw'
  subst hfe
  by_cases he : Even (B e e)
  · exact exists_generated_of_even hB hu hw huw hG hGu hGw hfu hfw heu hew he (hf'.trans hf.symm)
      hz hz'
  -- after the reflection the half difference has even square
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hεodd : Odd ε := by rcases hε with rfl | rfl <;> decide
  set R := reflectMap B q ε
  have hiso : ∀ x y, B (R x) (R y) = B x y := fun x y => by
    simp only [R, reflectMap_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hq, hB.eq q y]
    linear_combination 4 * ε * B x q * B y q * hεε
  set c := ε * B f q with hc
  have hdiff : f + (2 : ℤ) • e = R f + (2 : ℤ) • (e + c • q) := by
    simp only [R, reflectMap_apply, hc]
    module
  have hsq : B (R f + (2 : ℤ) • (e + c • q)) (R f + (2 : ℤ) • (e + c • q)) = B (R f) (R f) := by
    rw [← hdiff, hf', hiso, hf]
  have heven : Even (B (e + c • q) (e + c • q)) := by
    have hcc : Odd (c * c * ε) := ((hεodd.mul hchar).mul (hεodd.mul hchar)).mul hεodd
    have h : B (e + c • q) (e + c • q) = B e e + c * c * ε + 2 * (c * B e q) := by
      simp [hq, hB.eq q e]
      ring
    rw [h]
    exact ((Int.not_even_iff_odd.1 he).add_odd hcc).add ⟨c * B e q, by ring⟩
  rw [hdiff] at hz'
  obtain ⟨g, hg, hgf⟩ := exists_generated_of_even (f := R f) (e := e + c • q) (z := R z) hB hu hw
    huw hG hGu hGw (by simp [R, reflectMap_apply, hfu, hqu])
    (by simp [R, reflectMap_apply, hfw, hqw]) (by simp [heu, hqu]) (by simp [hew, hqw]) heven hsq
    (by rw [hiso, hz]) hz'
  exact ⟨g ∘ₗ R, hG _ _ hg hGq, by rw [LinearMap.comp_apply, hgf, ← hdiff]⟩

end HandleCalculus
