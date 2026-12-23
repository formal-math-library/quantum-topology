import Canon.Lemmas.FurtherTheory.StolzTeichner.Cylinder
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderRigidity

/-!
# Maps between cylinders

## Main results

* `FurtherTheory.SuperCylinder.exists_int_of_isGluing`: a cylinder that is glued from two others has
  the sum of their parameters as its parameter, up to integers.
* `FurtherTheory.SuperCylinder.exists_rotation`: a map of the circle to itself is a rotation on the
  core over each parameter.
-/

open TopologicalSpace Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory

open CSManifold

namespace CSManifold.Germ

variable {L M M' N : CSManifold.{0}} {A : Set L.space} {B : Set M.space} {B' : Set M'.space}
  {C : Set N.space} {ψ : {ψ : LocalHom M N // B ⊆ ψ.domain ∧ ψ.image B ⊆ C}} {f : Hom L M}
  {hf : A ⊆ (LocalHom.ofHom f).domain ∧ (LocalHom.ofHom f).image A ⊆ B} {x : L.space}

theorem eventually_eq {φ φ' : {φ : LocalHom L M // A ⊆ φ.domain ∧ φ.image A ⊆ B}}
    (h : (Quot.mk _ φ : Germ A B) = Quot.mk _ φ') (hx : x ∈ A) : ∀ᶠ y in 𝓝 x,
      ∃ (h : y ∈ φ.1.domain) (h' : y ∈ φ'.1.domain), φ.1.map ⟨y, h⟩ = φ'.1.map ⟨y, h'⟩ := by
  obtain ⟨U, h₁, h₂, hA, e⟩ := mk_eq_mk_iff.1 h
  exact (U.2.eventually_mem (hA hx)).mono fun y hy =>
    ⟨h₁ hy, h₂ hy, congrArg (fun k : Hom (L.sub U) M => k ⟨y, hy⟩) e⟩

theorem eventually_comp_eq {k : Hom L N}
    {hk : A ⊆ (LocalHom.ofHom k).domain ∧ (LocalHom.ofHom k).image A ⊆ C}
    (h : comp (Quot.mk _ ψ) (Quot.mk _ ⟨.ofHom f, hf⟩) = Quot.mk _ ⟨.ofHom k, hk⟩) (hx : x ∈ A) :
    ∀ᶠ y in 𝓝 x, ∃ h : f y ∈ ψ.1.domain, ψ.1.map ⟨f y, h⟩ = k y :=
  (eventually_eq h hx).mono fun _ ⟨h, _, e⟩ => ⟨(LocalHom.mem_domain_comp.1 h).2, e⟩

theorem eventually_comp_eq_comp {ψ' : {ψ : LocalHom M' N // B' ⊆ ψ.domain ∧ ψ.image B' ⊆ C}}
    {f' : Hom L M'} {hf' : A ⊆ (LocalHom.ofHom f').domain ∧ (LocalHom.ofHom f').image A ⊆ B'}
    (h : comp (Quot.mk _ ψ) (Quot.mk _ ⟨.ofHom f, hf⟩) =
      comp (Quot.mk _ ψ') (Quot.mk _ ⟨.ofHom f', hf'⟩)) (hx : x ∈ A) :
    ∀ᶠ y in 𝓝 x, ∃ (h : f y ∈ ψ.1.domain) (h' : f' y ∈ ψ'.1.domain),
      ψ.1.map ⟨f y, h⟩ = ψ'.1.map ⟨f' y, h'⟩ :=
  (eventually_eq h hx).mono fun _ ⟨h, h', e⟩ =>
    ⟨(LocalHom.mem_domain_comp.1 h).2, (LocalHom.mem_domain_comp.1 h').2, e⟩

end CSManifold.Germ

namespace SuperCylinder

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} {τ τ' σ : EuclideanSpace ℝ (Fin p) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ V} {hτ' : ContDiffOn ℝ ∞ τ' V} {hσ : ContDiffOn ℝ ∞ σ V}
  {h0 : ∀ s : V, 0 ≤ (τ s).im} {h0' : ∀ s : V, 0 ≤ (τ' s).im} {hσ0 : ∀ s : V, 0 ≤ (σ s).im}

theorem cover_mem_circle (s : V) (x : ℝ) : cover (s, (x : ℂ)) ∈ range (circle V q).incl :=
  (range_incl_circle V q).symm.subset ((cylinderHeight_cover _).trans (Complex.ofReal_im x))

theorem continuous_cover_mk (s : V) : Continuous fun z => cover (s, z) :=
  continuous_cover.comp (continuous_const.prodMk continuous_id)

/-- An isometry of a neighbourhood of the core of a cylinder that is a translation near the outgoing
circle is this translation near the incoming circle. -/
theorem eventually_eq_incoming
    {κ : LocalHom (planeDomain q (cylinderOpens V)) (planeDomain q (cylinderOpens V))}
    (hκ : EuclideanFamily.IsIsometry (.id _) (cylinderFamily V q) (cylinderFamily V q) κ)
    (hd : ∀ y : joinOpens (cylinderOpens V), y ∈ (cylinder q hτ h0).core → y ∈ κ.domain) {s : V}
    {c : ℂ} (h : ∀ x : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), ∃ hz : cover (s, z) ∈ κ.domain,
      κ.map ⟨_, hz⟩ = cover (s, c + z)) (x : ℝ) :
    ∀ᶠ z in 𝓝 (τ s + x), ∃ hz : cover (s, z) ∈ κ.domain, κ.map ⟨_, hz⟩ = cover (s, c + z) := by
  have e : (((τ s).re + x : ℝ) : ℂ) + (τ s).im * Complex.I = τ s + x := by
    rw [Complex.ofReal_add, add_right_comm, Complex.re_add_im]
  exact e ▸ eventually_eq_translate hκ (fun t ht => hd _ ((mem_core_cylinder q hτ h0).2 (by
    rw [cylinderHeight_cover, param_cover]
    simpa using ht))) (h _) (right_mem_Icc.2 (h0 s))

theorem exists_int_of_translate_eq {s : V} {x : ℂ}
    (h : translate q hσ (cover (s, (0 : ℝ))) = cover (s, x)) : ∃ n : ℤ, σ s = x + n := by
  rw [translate_cover, Complex.ofReal_zero, add_zero] at h
  exact wind_eq_iff.1 (cover_eq_iff.1 h).2

/-- If a map of cylinders is the identity on both circles, then the parameters are equal up to
integers. -/
theorem exists_int_of_map (φ : Bordism.Map (.id _) (cylinder q hτ h0) (cylinder q hσ hσ0))
    (h : φ.onSource = .id _) (h' : φ.onTarget = .id _) (s : V) : ∃ n : ℤ, σ s = τ s + n := by
  obtain ⟨κ, e, hκ⟩ := φ.isIsometric
  have h₁ := φ.incoming_comp
  have h₂ := φ.outgoing_comp
  rw [e, h] at h₁
  rw [e, h'] at h₂
  replace h₁ := (Germ.comp_id _).symm.trans h₁
  replace h₂ := (Germ.comp_id _).symm.trans h₂
  have k (x : ℝ) : ∀ᶠ z in 𝓝 (x : ℂ), ∃ hz : cover (s, z) ∈ κ.1.domain,
      κ.1.map ⟨_, hz⟩ = cover (s, 0 + z) :=
    ((continuous_cover_mk s).continuousAt.eventually (Germ.eventually_comp_eq h₂.symm
      (cover_mem_circle s x))).mono fun z ⟨hz, e⟩ => ⟨hz, e.trans (by rw [zero_add]; rfl)⟩
  obtain ⟨hz, e⟩ := (eventually_eq_incoming hκ κ.2.1 k 0).self_of_nhds
  obtain ⟨hz', e'⟩ := (Germ.eventually_comp_eq h₁.symm (cover_mem_circle s 0)).self_of_nhds
  refine exists_int_of_translate_eq (hσ := hσ) (q := q) (e'.symm.trans
    ((congrArg κ.1.map (Subtype.ext (translate_cover q hτ (s, _)))).trans (e.trans ?_)))
  rw [zero_add, Complex.ofReal_zero, add_zero]

/-- If a cylinder is glued from two others, then its parameter is the sum of theirs, up to
integers. -/
theorem exists_int_of_isGluing {g₁ : Germ (cylinder q hτ h0).core (cylinder q hσ hσ0).core}
    {g₂ : Germ (cylinder q hτ' h0').core (cylinder q hσ hσ0).core} (g : Bordism.IsGluing g₁ g₂)
    (s : V) : ∃ n : ℤ, σ s = τ' s + τ s + n := by
  obtain ⟨⟨⟨κ₁, e₁, hκ₁⟩, ⟨κ₂, e₂, hκ₂⟩⟩, ⟨h₁, h₂, h₃⟩, -⟩ := g
  rw [e₁] at h₁ h₃
  rw [e₂] at h₂ h₃
  have k₂ (x : ℝ) : ∀ᶠ z in 𝓝 (x : ℂ), ∃ hz : cover (s, z) ∈ κ₂.1.domain,
      κ₂.1.map ⟨_, hz⟩ = cover (s, 0 + z) :=
    ((continuous_cover_mk s).continuousAt.eventually (Germ.eventually_comp_eq h₂
      (cover_mem_circle s x))).mono fun z ⟨hz, e⟩ => ⟨hz, e.trans (by rw [zero_add]; rfl)⟩
  have k₁ (x : ℝ) : ∀ᶠ z in 𝓝 (x : ℂ), ∃ hz : cover (s, z) ∈ κ₁.1.domain,
      κ₁.1.map ⟨_, hz⟩ = cover (s, τ' s + z) := by
    filter_upwards [(continuous_cover_mk s).continuousAt.eventually
      (Germ.eventually_comp_eq_comp h₃ (cover_mem_circle s x)),
      (continuous_const.add continuous_id).continuousAt.eventually
        (eventually_eq_incoming hκ₂ κ₂.2.1 k₂ x)] with z ⟨hz, hz', e⟩ ⟨hz'', e'⟩
    refine ⟨hz, e.trans ((congrArg κ₂.1.map (Subtype.ext ?_)).trans (e'.trans ?_))⟩
    · exact translate_cover q hτ' (s, z)
    · rw [zero_add]
      rfl
  obtain ⟨hz, e⟩ := (eventually_eq_incoming hκ₁ κ₁.2.1 k₁ 0).self_of_nhds
  obtain ⟨hz', e'⟩ := (Germ.eventually_comp_eq h₁ (cover_mem_circle s 0)).self_of_nhds
  refine exists_int_of_translate_eq (hσ := hσ) (q := q) (e'.symm.trans
    ((congrArg κ₁.1.map (Subtype.ext (translate_cover q hτ (s, _)))).trans (e.trans ?_)))
  rw [Complex.ofReal_zero, add_zero]

/-- The translation depends on its parameter up to integers. -/
theorem translate_congr (hτ : ContDiffOn ℝ ∞ τ V) (hσ : ContDiffOn ℝ ∞ σ V)
    (h : ∀ s ∈ V, ∃ n : ℤ, σ s = τ s + n) : translate q hσ = translate q hτ :=
  have key := fun {ρ : EuclideanSpace ℝ (Fin p) → ℂ} (hρ : ContDiffOn ℝ ∞ ρ V)
    (e : ∀ s ∈ V, wind (ρ s) = wind (τ s + 0)) => translate_comp q contDiffOn_const hτ hρ e
  (key hσ fun s hs => (wind_eq_iff.2 (h s hs)).trans (by rw [add_zero])).symm.trans
    (key hτ fun s _ => by rw [add_zero])

/-- Cylinders with the same parameter up to integers are isomorphic. -/
def cylinderMap (h : ∀ s ∈ V, ∃ n : ℤ, σ s = τ s + n) :
    Bordism.Map (.id _) (cylinder q hτ h0) (cylinder q hσ hσ0) where
  onSurface := .ofSubset fun y hy => by
    have hy := (mem_core_cylinder q hτ h0).1 hy
    obtain ⟨n, hn⟩ := h _ (param (V := V) y).2
    refine (mem_core_cylinder q hσ hσ0).2 ?_
    rwa [hn, Complex.add_im, Complex.intCast_im, add_zero]
  isIsometric := ⟨_, rfl, (cylinderFamily V q).isIsometry_id⟩
  onSource := .id _
  onTarget := .id _
  incoming_comp := Quot.sound ((agreeNear_ofHom_comp (f := .id _) rfl _).trans
    (agreeNear_ofHom_comp (g := .id (planeDomain q (cylinderOpens V))) (f := translate q hτ)
      (k := translate q hσ) (translate_congr hτ hσ h).symm _).symm)
  outgoing_comp := Quot.sound ((agreeNear_ofHom_comp (f := .id _) rfl _).trans
    (agreeNear_ofHom_comp (g := .id _) rfl _).symm)

/-- An affine isometry that preserves the real line and the upper half plane near a real number is a
translation by a real number. -/
theorem eq_one_of_sides {a u : ℂ} {x : ℝ} (hu : ‖u‖ = 1)
    (h : ∀ᶠ z in 𝓝 (x : ℂ), z.im = 0 → (a + u * z).im = 0)
    (hp : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → 0 < (a + u * z).im) : u = 1 ∧ a.im = 0 := by
  have hc (w : ℂ) : Tendsto (fun t : ℝ => (x : ℂ) + t * w) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have e (w : ℂ) (t : ℝ) : (a + u * (x + t * w)).im = (a + u * x).im + t * (u * w).im := by
    rw [mul_add, mul_left_comm, ← add_assoc, Complex.add_im, Complex.im_ofReal_mul]
  have h0 : (a + u * x).im = 0 := h.self_of_nhds (Complex.ofReal_im x)
  obtain ⟨t, ht, ht0⟩ := (((hc 1).eventually h).and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, hr0⟩ := (((hc Complex.I).eventually hp).and self_mem_nhdsWithin).exists
  have h₁ := ht (by simp)
  have h₂ := hr (by simpa using hr0)
  rw [e, h0, zero_add, mul_one] at h₁
  rw [e, h0, zero_add, Complex.mul_I_im] at h₂
  have h₃ : u.im = 0 := (mul_eq_zero.1 h₁).resolve_left (ne_of_gt ht0)
  have h₄ : (u.re : ℂ) = u := Complex.ext rfl h₃.symm
  have h₅ : u = 1 := by
    rw [← h₄, Complex.norm_real, Real.norm_of_nonneg (pos_of_mul_pos_right h₂ hr0.le).le] at hu
    rw [← h₄, hu, Complex.ofReal_one]
  exact ⟨h₅, by rwa [h₅, one_mul, Complex.add_im, Complex.ofReal_im, add_zero] at h0⟩

/-- A map of the circle to itself rotates the core over each parameter. -/
theorem exists_rotation (φ : Collar.Map (.id _) (circle V q) (circle V q)) (s : V) :
    ∃ c : ℝ, ∀ (x : ℝ) (y : range (circle V q).incl), y.1 = cover (s, (x : ℂ)) →
      (φ.germ.toFun y).1 = cover (s, ((c + x : ℝ) : ℂ)) := by
  obtain ⟨κ, e, hκ, -, hp, -⟩ := φ.exists_isMap
  have hφ (y) : (φ.germ.toFun y).1 = κ.1.map ⟨y.1, κ.2.1 y.2⟩ := by
    rw [e]
    rfl
  have key (x : ℝ) : ∃ a : ℂ, a.im = 0 ∧ ∀ᶠ z in 𝓝 (x : ℂ), ∃ hz : cover (s, z) ∈ κ.1.domain,
      κ.1.map ⟨_, hz⟩ = cover (s, a + z) := by
    obtain ⟨a, u, hu, h⟩ := exists_affine hκ (κ.2.1 (cover_mem_circle s x))
    have h₁ (z : ℂ) : z.im = 0 → cover (s, z) ∈ range (circle V q).incl := fun hz =>
      (range_incl_circle V q).symm.subset ((cylinderHeight_cover _).trans hz)
    obtain ⟨rfl, ha⟩ : u = 1 ∧ a.im = 0 := by
      refine eq_one_of_sides (x := x) hu (h.mono fun z ⟨hz, e⟩ h0 => ?_)
        (h.mono fun z ⟨hz, e⟩ h0 => ?_)
      · exact (cylinderHeight_cover (s, a + u * z)).symm.trans
          ((congrArg cylinderHeight e).symm.trans
            ((range_incl_circle V q).subset (κ.2.2 ⟨⟨_, hz⟩, h₁ z h0, rfl⟩)))
      · exact (cylinderHeight_cover (s, a + u * z)).subst (e ▸ hp ⟨⟨_, hz⟩,
          h0.trans_eq (cylinderHeight_cover (s, z)).symm, rfl⟩)
    exact ⟨a, ha, h.mono fun z ⟨hz, e⟩ => ⟨hz, e.trans (by rw [one_mul])⟩⟩
  choose a ha h using key
  have hl : IsLocallyConstant fun x => wind (a x) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    refine (Complex.continuous_ofReal.continuousAt.eventually (h x)).mono fun y ⟨hy, e⟩ => ?_
    obtain ⟨hy', e'⟩ := (h y).self_of_nhds
    have := (cover_eq_iff.1 (e'.symm.trans e)).2
    rw [wind_add, wind_add] at this
    exact mul_right_cancel₀ (wind_ne_zero _) this
  refine ⟨(a 0).re, ?_⟩
  rintro x ⟨_, hy⟩ rfl
  refine (hφ _).trans ?_
  obtain ⟨hx, e⟩ := (h x).self_of_nhds
  refine e.trans (cover_congr s ?_)
  rw [wind_add, hl.apply_eq_of_preconnectedSpace x 0, ← wind_add, Complex.ofReal_add]
  exact congrArg (fun a => wind (a + x)) (Complex.ext rfl (ha 0))

end SuperCylinder

end FurtherTheory

end
