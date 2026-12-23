/-
The K-theory of the spaces of flags of ideals is spanned by the fixed points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.AdditiveFunctions
import Canon.Lemmas.FurtherNotions.HilbertAction.DirectSums
import Canon.Lemmas.FurtherNotions.HilbertAction.Saturation
import Canon.Lemmas.FurtherNotions.HilbertAction.StructureSheaf
import Canon.Lemmas.FurtherNotions.HilbertAction.Twists

/-!
# Dévissage to the fixed points

For parameters `q` and `t` without relations, the classes of the skyscraper sheaves of the fixed
points of the torus span the equivariant K-theory of the spaces of flags of ideals.

An additive function that vanishes at the skyscraper sheaves vanishes: otherwise there is a sheaf on
which it is not zero and takes the same value at all subsheaves that do not vanish at some fixed
point.  A function of weight `w` on the chart of this point kills the sections of such a sheaf, as
it would give an isomorphism of a subsheaf with a twist of another one.  So up to sheaves that
vanish at the point the sheaf is a skyscraper.

## Main results

* `Supplements.HilbertKTheory.IsAdditive.eq_zero_of_forall_skyscraper`: an additive function is
  determined by its values at the skyscraper sheaves.
* `Supplements.HilbertKTheory.span_sheafClass_skyscraper`: their classes span the K-theory.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ} {A B : Site s}

/-- The sheaf has no sections on the chart of the fixed point. -/
def VanishesAt (F : Site s ⥤ ModuleCat.{0} ℂ) (c : FixedFlag s) : Prop :=
  ∀ A : Site s, A.chart = c.frames → ∀ x : F.obj A, x = 0

/-- The sites over the chart of a fixed point. -/
theorem FixedFlag.exists_eq_site {c : FixedFlag s} (hA : A.chart = c.frames) :
    ∃ w, A = c.site w := by
  obtain ⟨⟨M, hM⟩, w⟩ := A
  obtain rfl : M = c.frames := hA
  exact ⟨w, rfl⟩

/-- The homogeneous parts of functions at a fixed point. -/
theorem FixedFlag.exists_fn_eq_proj (c : FixedFlag s) (w u : ℤ × ℤ) (f : Functions c.frames) :
    ∃ k : c.site w ⟶ c.site u, Hom.fn k = GradedRing.proj (piece c.frames) (u - w) f :=
  ⟨homOf (A := c.site w) (B := c.site u) (w := u - w) (subset_refl _)
    (SetLike.coe_mem (DirectSum.decompose (piece c.frames) f (u - w))) rfl, rfl⟩

theorem vanishesAt_iff {c : FixedFlag s} :
    VanishesAt F c ↔ ∀ (w : ℤ × ℤ) (x : F.obj (c.site w)), x = 0 := by
  refine ⟨fun h w => h (c.site w) rfl, fun h A hA => ?_⟩
  obtain ⟨w, rfl⟩ := FixedFlag.exists_eq_site hA
  exact h w

theorem VanishesAt.of_injective {c : FixedFlag s} (h : VanishesAt G c) (f : F ⟶ G)
    (hf : ∀ A, Function.Injective (f.app A)) : VanishesAt F c := fun A hA _ =>
  hf A ((h A hA _).trans (map_zero _).symm)

theorem VanishesAt.of_surjective {c : FixedFlag s} (h : VanishesAt F c) (f : F ⟶ G)
    (hf : ∀ A, Function.Surjective (f.app A)) : VanishesAt G c := fun A hA y => by
  obtain ⟨x, rfl⟩ := hf A y
  rw [h A hA x, map_zero]

/-- A coherent sheaf without sections on the charts of the fixed points is zero. -/
theorem IsCoherent.eq_zero_of_vanishesAt (hF : IsCoherent F) (h : ∀ c, VanishesAt F c) (A : Site s)
    (y : F.obj A) : y = 0 := by
  refine (Submodule.mem_bot ℂ).1 (mem_of_forall_flag hF.isLinear (q := fun _ => ⊥)
    (fun f z hz => ?_) fun c => ?_)
  · rw [(Submodule.mem_bot ℂ).1 hz, map_zero]
    exact zero_mem _
  · let ρ : c.site A.weight ⟶ A.inter (c.site 0) := homOf (A := c.site A.weight)
      (B := A.inter (c.site 0)) Finset.subset_union_right one_mem_piece (sub_self _)
    obtain ⟨A', k, x, hk, hx⟩ := hF.exists_eq (ρ := ρ) rfl (F.map (interHom A (c.site 0)) y)
    obtain ⟨w, f, g, hfg, -, hg⟩ := hk.exists_square ρ
    have h1 := hx f g hfg
    rw [h c A' (hk.1.antisymm (Hom.le k)) x, map_zero] at h1
    have h2 := (hg (subset_refl _)).eq_zero h1.symm
    obtain ⟨A₂, k₂, hk₂, h3⟩ := hF.exists_map_eq_zero (ρ := interHom A (c.site 0)) rfl h2
    obtain ⟨v, u, hu, j, hj, hunit⟩ := hk₂.exists_mulHom Finset.subset_union_left
    refine ⟨v, u, hu, hunit, (Submodule.mem_bot ℂ).2 ?_⟩
    rw [← hj, ← map_map, h3, map_zero]

theorem vanishesAt_of_up {c : FixedFlag s}
    (h : ∀ (v : ℤ × ℤ) (x : F.obj ((c.site 0).up v)), x = 0) : VanishesAt F c :=
  vanishesAt_iff.2 fun w => by
    have h1 := h w
    rwa [show (c.site 0).up w = c.site w from congrArg c.site (zero_add w)] at h1

section Step

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q t : K}
  {e : (Site s ⥤ ModuleCat.{0} ℂ) → V} (he : IsAdditive q t e) {c : FixedFlag s}
  {U : Set (FixedFlag s)}
  (H : ∀ F, IsCoherent F → (∀ d ∈ U, VanishesAt F d) → VanishesAt F c → e F = 0)

include he

/-- Some quotient has the same value at all subsheaves that do not vanish at the point. -/
theorem exists_uniform_quotient (hF : IsCoherent F) (hU : ∀ d ∈ U, VanishesAt F d) (h0 : e F ≠ 0) :
    ∃ G, IsCoherent G ∧ (∀ d ∈ U, VanishesAt G d) ∧ e G ≠ 0 ∧
      ∀ {p : ∀ A, Submodule ℂ (G.obj A)} (hp : IsSubsheaf G p), ¬ VanishesAt hp.functor c →
        e hp.functor = e G := by
  obtain ⟨n, w, x, hx⟩ := hF.finite (c.site 0)
  let Φ : (∀ A, Submodule ℂ (F.obj A)) →
      Submodule (Functions c.frames) (Fin n → Functions c.frames) := fun p =>
    combinations x fun v => p ((c.site 0).up v)
  let S := {I | ∃ (p : ∀ A, Submodule ℂ (F.obj A)) (hp : IsSubsheaf F p),
    e hp.functor ≠ e F ∧ I = Φ p}
  have hbot : IsSubsheaf F fun _ => ⊥ :=
    { map_mem := fun f x hx => by
        rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
        exact zero_mem _
      exists_map_mem := fun ρ hρ x hx => by
        obtain ⟨A', k, hk, h⟩ := hF.exists_map_eq_zero hρ ((Submodule.mem_bot ℂ).1 hx)
        exact ⟨A', k, hk, (Submodule.mem_bot ℂ).2 h⟩ }
  have hS : S.Nonempty := ⟨_, _, hbot, by
    rw [he.eq_zero (hbot.isCoherent hF) fun A x => hbot.incl_injective A
      (((Submodule.mem_bot ℂ).1 (hbot.incl_mem x)).trans (map_zero _).symm)]
    exact h0.symm, rfl⟩
  obtain ⟨_, ⟨p, hp, hep, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherian (Functions c.frames) (Fin n → Functions c.frames)) S hS
  have hG := hp.isCoherent_quotient hF
  refine ⟨hp.quotient, hG, fun d hd => (hU d hd).of_surjective hp.proj hp.proj_surjective,
    fun h => hep ?_, fun {r} hr hrc => ?_⟩
  · rw [he.eq_add_quotient hF hp, h, add_zero]
  · suffices h : e hr.quotient = 0 by rw [he.eq_add_quotient hG hr, h, add_zero]
    by_contra hne
    have hr' := hr.isCoherent_quotient hG
    let f := hp.proj ≫ hr.proj
    have hf : ∀ {A} (x : F.obj A), f.app A x = hr.proj.app A (hp.proj.app A x) := fun x => rfl
    have hk := isSubsheaf_ker hr' f
    have h1 := he.eq_ker_add hF hr' f fun A => (hr.proj_surjective A).comp (hp.proj_surjective A)
    have h2 := hmax _ ⟨_, hk, fun h => hne (by rwa [h, left_eq_add] at h1), rfl⟩
    have h3 : Φ p ≤ Φ fun A => LinearMap.ker (f.app A).hom := combinations_mono fun v y hy => by
      show f.app _ y = 0
      rw [hf, hp.proj_eq_zero.2 hy, map_zero]
    have h4 := le_of_combinations_le hF.isLinear hx (fun f _ hz => hp.map_mem f hz)
      (not_lt_iff_le_imp_ge.1 h2 h3)
    refine hrc (vanishesAt_of_up fun v z => hr.incl_injective _ ?_)
    rw [map_zero]
    obtain ⟨y, hy⟩ := hp.proj_surjective _ (hr.incl.app _ z)
    rw [← hy]
    refine hp.proj_eq_zero.2 (h4 v ?_)
    show f.app _ y = 0
    rw [hf, hy]
    exact hr.proj_eq_zero.2 (hr.incl_mem z)

include H

/-- The value at a sheaf that maps injectively at the point into a uniform one. -/
theorem eq_of_injective_at (hF : IsCoherent F)
    (hsub : ∀ {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p), ¬ VanishesAt hp.functor c →
      e hp.functor = e F) (hG : IsCoherent G) (hU : ∀ d ∈ U, VanishesAt G d) (f : G ⟶ F)
    (hf : ∀ (A : Site s), A.chart = c.frames → ∀ x : G.obj A, f.app A x = 0 → x = 0)
    (hc : ¬ VanishesAt G c) : e G = e F := by
  have hk := isSubsheaf_ker hF f
  have hr := isSubsheaf_range hG hF f
  rw [he.eq_ker_add_range hG hF f, H _ (hk.isCoherent hG)
    (fun d hd => (hU d hd).of_injective hk.incl hk.incl_injective) fun A hA x =>
      hk.incl_injective A ((hf A hA _ (hk.incl_mem x)).trans (map_zero _).symm), zero_add]
  refine hsub hr fun h => hc fun A hA x => hf A hA x ?_
  obtain ⟨y, hy⟩ := hr.exists_incl_eq (A := A) ⟨x, rfl⟩
  exact hy.symm.trans ((congrArg _ (h A hA y)).trans (map_zero _))

/-- The value at a sheaf that is generated at the point by a section with the relations of a section
of a uniform sheaf. -/
theorem eq_of_generator (hF : IsCoherent F) (hFU : ∀ d ∈ U, VanishesAt F d)
    (hsub : ∀ {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p), ¬ VanishesAt hp.functor c →
      e hp.functor = e F) (hG : IsCoherent G) (hGU : ∀ d ∈ U, VanishesAt G d) {w : ℤ × ℤ}
    {x : F.obj (c.site w)} (hx : x ≠ 0) {y : G.obj (c.site w)}
    (hxy : ∀ {A : Site s} (h : c.site w ⟶ A), A.chart = c.frames → F.map h x = 0 → G.map h y = 0)
    (hy : ∀ {A : Site s}, A.chart = c.frames → ∀ b : G.obj A, ∃ h : c.site w ⟶ A,
      b = G.map h y) :
    (e G = e F ∨ e G = 0) ∧ ((∀ {A : Site s} (h : c.site w ⟶ A), A.chart = c.frames →
      G.map h y = 0 → F.map h x = 0) → e G = e F) := by
  have hFG := hF.directSum hG
  let z : (directSum F G).obj (c.site w) := directSumMk x y
  have hΓ := isSubsheaf_saturation hFG z
  have hΓc := hΓ.isCoherent hFG
  have hΓU : ∀ d ∈ U, VanishesAt hΓ.functor d := fun d hd A hA a => hΓ.incl_injective A
    (directSum_ext ((hFU d hd A hA _).trans (hFU d hd A hA _).symm)
      ((hGU d hd A hA _).trans (hGU d hd A hA _).symm))
  let p₁ := hΓ.incl ≫ directSumFst F G
  let p₂ := hΓ.incl ≫ directSumSnd F G
  have hmem : ∀ {A : Site s}, A.chart = c.frames → ∀ a : hΓ.functor.obj A,
      ∃ h : c.site w ⟶ A, p₁.app A a = F.map h x ∧ p₂.app A a = G.map h y := fun {A} hA a => by
    obtain ⟨h, hh⟩ := hΓ.incl_mem a A (𝟙 A) hA.ge
    rw [CategoryTheory.Functor.map_id] at hh
    refine ⟨h, ?_, ?_⟩
    · exact (congrArg ((directSumFst F G).app A) hh).trans (app_map h z)
    · exact (congrArg ((directSumSnd F G).app A) hh).trans (app_map h z)
  have hex : ∀ {A : Site s} (h : c.site w ⟶ A), ∃ a : hΓ.functor.obj A,
      p₁.app A a = F.map h x ∧ p₂.app A a = G.map h y := fun {A} h => by
    obtain ⟨a, ha⟩ := hΓ.exists_incl_eq (A := A) (x := (directSum F G).map h z) fun B k _ =>
      ⟨h ≫ k, map_map h k z⟩
    refine ⟨a, ?_, ?_⟩
    · exact (congrArg ((directSumFst F G).app A) ha).trans (app_map h z)
    · exact (congrArg ((directSumSnd F G).app A) ha).trans (app_map h z)
  have hp₁ : ∀ A : Site s, A.chart = c.frames → ∀ a : hΓ.functor.obj A, p₁.app A a = 0 → a = 0 :=
    fun A hA a ha => by
      obtain ⟨h, h1, h2⟩ := hmem hA a
      have h3 := hxy h hA (h1.symm.trans ha)
      exact hΓ.incl_injective A ((directSum_ext (ha.trans (map_zero _).symm)
        ((h2.trans h3).trans (map_zero _).symm)).trans (map_zero _).symm)
  have h1 : e hΓ.functor = e F := eq_of_injective_at he H hF hsub hΓc hΓU p₁ hp₁ fun h => hx (by
    obtain ⟨a, ha, -⟩ := hex (𝟙 (c.site w))
    rw [h _ rfl a, map_zero, F.map_id] at ha
    exact ha.symm)
  have hk := isSubsheaf_ker hG p₂
  have hr := isSubsheaf_range hΓc hG p₂
  have h2 : e hr.quotient = 0 := H _ (hr.isCoherent_quotient hG)
    (fun d hd => (hGU d hd).of_surjective hr.proj hr.proj_surjective) fun A hA b => by
      obtain ⟨b, rfl⟩ := hr.proj_surjective A b
      refine hr.proj_eq_zero.2 ?_
      obtain ⟨h, rfl⟩ := hy hA b
      obtain ⟨a, -, ha⟩ := hex h
      exact ⟨a, ha⟩
  have h3 := he.eq_ker_add_range hΓc hG p₂
  rw [← add_zero (e hr.functor), ← h2, ← he.eq_add_quotient hG hr, h1] at h3
  have hkU : ∀ d ∈ U, VanishesAt hk.functor d := fun d hd =>
    (hΓU d hd).of_injective hk.incl hk.incl_injective
  refine ⟨?_, fun hyx => ?_⟩
  · by_cases hkc : VanishesAt hk.functor c
    · rw [H _ (hk.isCoherent hΓc) hkU hkc, zero_add] at h3
      exact Or.inl h3.symm
    · rw [eq_of_injective_at he H hF hsub (hk.isCoherent hΓc) hkU (hk.incl ≫ p₁) (fun A hA a ha =>
        hk.incl_injective A ((hp₁ A hA _ ha).trans (map_zero _).symm)) hkc] at h3
      exact Or.inr (left_eq_add.1 h3)
  · rw [H _ (hk.isCoherent hΓc) hkU fun A hA a => ?_, zero_add] at h3
    · exact h3.symm
    · obtain ⟨h, h4, h5⟩ := hmem hA (hk.incl.app A a)
      refine hk.incl_injective A ((hp₁ A hA _ (h4.trans (hyx h hA ?_))).trans (map_zero _).symm)
      exact h5.symm.trans (hk.incl_mem a)

variable (hq : ∀ w : ℤ × ℤ, q ^ w.1 * t ^ w.2 = 1 → w = 0) (hq0 : q ≠ 0) (ht0 : t ≠ 0)

include hq hq0 ht0

/-- Functions of nonzero weights kill the sections of a uniform sheaf at the point. -/
theorem map_eq_zero_of_uniform (hF : IsCoherent F) (hU : ∀ d ∈ U, VanishesAt F d) (h0 : e F ≠ 0)
    (hsub : ∀ {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p), ¬ VanishesAt hp.functor c →
      e hp.functor = e F) {w v : ℤ × ℤ} (hv : v ≠ 0) (g : c.site w ⟶ (c.site w).up v)
    (x : F.obj (c.site w)) : F.map g x = 0 := by
  by_contra hy
  have hS := isSubsheaf_saturation hF (F.map g x)
  obtain ⟨y, hy'⟩ := hS.exists_incl_eq (A := (c.site w).up v) (x := F.map g x) fun B k _ => ⟨k, rfl⟩
  have hSc := hS.isCoherent hF
  have hSe : e hS.functor = e F := hsub hS fun h => hy (by rw [← hy', h _ rfl y, map_zero])
  have hD := hSc.shift v
  have hDe := he.eq_smul hSc hD v (Iso.refl _)
  have hχ : q ^ v.1 * t ^ v.2 ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ ht0)
  have h1 := (eq_of_generator he H hF hU hsub hD (fun d hd A hA b =>
    hS.incl_injective (A.up v) ((hU d hd (A.up v) hA _).trans (map_zero _).symm)) (x := x) (y := y)
    (fun h => hy (by rw [h, map_zero])) (fun {A} h hA hx => ?_) fun {A} hA b => ?_).1
  · rw [hDe, hSe] at h1
    rcases h1 with h1 | h1
    · have h2 : (q ^ v.1 * t ^ v.2 - 1) • e F = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      exact hv (hq v (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h0)))
    · exact (smul_ne_zero hχ h0) h1
  · let g' : A ⟶ A.up v := homOf (B := A.up v) (subset_refl _)
      (res_mem_piece (Hom.le h) (Hom.mem g)) (by
        show A.weight + v - A.weight = w + v - w
        abel)
    have h2 : g ≫ Hom.up h v = h ≫ g' := hom_ext (by
      rw [comp_fn, comp_fn, up_fn, homOf_fn, mul_comm]
      exact congrArg (· * _) (res_self _ _).symm)
    refine hS.incl_injective (A.up v) ((app_map (Hom.up h v) y).trans ?_)
    rw [hy', map_map, h2, ← map_map, hx, map_zero]
    exact (map_zero _).symm
  · obtain ⟨k, hk⟩ := hS.incl_mem (A := A.up v) b (A.up v) (𝟙 _) hA.ge
    refine ⟨homOf (A := c.site w) hA.ge (Hom.mem k) (by
      show A.weight - w = A.weight + v - (w + v)
      abel), hS.incl_injective (A.up v) ?_⟩
    rw [F.map_id] at hk
    refine Eq.trans hk (Eq.trans ?_ (app_map (f := hS.incl) (Hom.up _ v) y).symm)
    rw [hy']
    exact map_congr rfl _

/-- If an additive function vanishes at the skyscraper sheaf of a point and at all sheaves that
vanish there, then it vanishes. -/
theorem eq_zero_of_skyscraper (hc : c ∉ U) (hsky : e c.skyscraper = 0) (hF : IsCoherent F)
    (hU : ∀ d ∈ U, VanishesAt F d) : e F = 0 := by
  by_contra h0
  obtain ⟨G, hG, hGU, hG0, hsub⟩ := exists_uniform_quotient he (c := c) hF hU h0
  obtain ⟨w, x, hx⟩ : ∃ (w : ℤ × ℤ) (x : G.obj (c.site w)), x ≠ 0 := by
    by_contra h
    push Not at h
    exact hG0 (H G hG hGU (vanishesAt_iff.2 h))
  have hkill : ∀ {v : ℤ × ℤ}, v ≠ 0 → ∀ {u : ℤ × ℤ} (h : c.site w ⟶ c.site u)
      {f g : Functions c.frames}, g ∈ piece c.frames v →
        Hom.fn h = GradedRing.proj (piece c.frames) (u - w) (f * g) → G.map h x = 0 := by
    intro v hv u h f g hg hh
    let g₁ : c.site w ⟶ (c.site w).up v := homOf (B := (c.site w).up v) (subset_refl _) hg
      (add_sub_cancel_left w v)
    obtain ⟨h', hh'⟩ := c.exists_fn_eq_proj (w + v) u f
    have h1 : g₁ ≫ h' = h := hom_ext (by
      have h2 := DirectSum.coe_decompose_mul_add_of_right_mem (piece c.frames) (i := u - (w + v))
        (a := f) hg
      rw [sub_add_eq_sub_sub, sub_add_cancel] at h2
      rw [hh, comp_fn, hh', mul_comm, sub_add_eq_sub_sub]
      exact (congrArg (_ * ·) (res_self _ _)).trans h2.symm)
    rw [← h1, ← map_map, map_eq_zero_of_uniform he H hq hq0 ht0 hG hGU hG0 hsub hv g₁ x, map_zero]
  have hact : ∀ f : Functions c.frames, ∀ {u : ℤ × ℤ} (h : c.site w ⟶ c.site u),
      Hom.fn h = GradedRing.proj (piece c.frames) (u - w) (f - algebraMap ℂ _ (c.eval f)) →
        G.map h x = 0 := by
    intro f
    induction f using functions_induction with
    | hC a =>
      intro u h hh
      refine hG.isLinear.map_zero (hh.trans ?_) x
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self, map_zero]
    | hadd f g hf hg =>
      intro u h hh
      rw [map_add, map_add, add_sub_add_comm, map_add] at hh
      obtain ⟨k, hk⟩ := c.exists_fn_eq_proj w u (f - algebraMap ℂ _ (c.eval f))
      obtain ⟨l, hl⟩ := c.exists_fn_eq_proj w u (g - algebraMap ℂ _ (c.eval g))
      rw [← hk, ← hl] at hh
      rw [hG.isLinear.map_add hh x, hf k hk, hg l hl, add_zero]
    | hmul f B m b hf =>
      intro u h hh
      by_cases hm : m = b
      · rw [hm, coeff_basis, if_pos rfl, mul_one] at hh
        exact hf h hh
      · rw [map_mul, c.eval_coeff, if_neg hm, mul_zero, map_zero, sub_zero] at hh
        exact hkill (fun h => hm (degree_injective (sub_eq_zero.1 h))) h (coeff_mem_piece B m b) hh
  have hsky' := c.isCoherent_skyscraper.shift (-w)
  let r : c.site 0 ⟶ (c.site w).up (-w) := restrict (A := c.site 0) (B := (c.site w).up (-w))
    (subset_refl _) (add_neg_cancel w).symm
  let y : (shift (-w) ⋙ c.skyscraper).obj (c.site w) := c.skyscraper.map r c.one
  have hy : ∀ {u : ℤ × ℤ} (h : c.site w ⟶ c.site u),
      (shift (-w) ⋙ c.skyscraper).map h y = 0 ↔ c.eval (Hom.fn h) = 0 := fun {u} h => by
    have h1 : (shift (-w) ⋙ c.skyscraper).map h y =
        c.skyscraper.map (r ≫ Hom.up h (-w)) c.one := map_map r (Hom.up h (-w)) c.one
    rw [h1]
    refine (c.map_one_eq_zero (w := u + -w) _).trans ?_
    rw [comp_fn, up_fn, restrict_fn, map_one, one_mul]
  have hone : Hom.fn (𝟙 (c.site w)) = 1 := rfl
  refine hG0 ?_
  rw [← (eq_of_generator he H hG hGU hsub hsky' (fun d hd => vanishesAt_iff.2 fun u b =>
    c.eq_zero_of_ne (fun h => hc (h ▸ hd)) (w := u + -w) b) hx (y := y)
    (fun {A} h hA h1 => ?_) fun {A} hA b => ?_).2 fun {A} h hA h1 => ?_]
  · rw [he.eq_smul c.isCoherent_skyscraper hsky' (-w) (Iso.refl _), hsky, smul_zero]
  · obtain ⟨u, rfl⟩ := FixedFlag.exists_eq_site hA
    refine (hy h).2 ?_
    by_cases hu : u = w
    · subst hu
      obtain ⟨k, hk⟩ := c.exists_fn_eq_proj u u (Hom.fn h - algebraMap ℂ _ (c.eval (Hom.fn h)))
      have h2 := hG.linear (c.eval (Hom.fn h)) (𝟙 _) k h (by
        have hmem : Hom.fn h - algebraMap ℂ _ (c.eval (Hom.fn h)) ∈ piece c.frames (u - u) := by
          refine sub_mem (Hom.mem h) ?_
          rw [sub_self, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ one_mem_piece
        rw [hk, hone, GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hmem,
          Algebra.algebraMap_eq_smul_one, add_sub_cancel])
      have h3 := congrArg (fun l : G.obj (c.site u) ⟶ G.obj (c.site u) => l x) h2
      have h4 : G.map h x = c.eval (Hom.fn h) • G.map (𝟙 _) x + G.map k x := h3
      rw [h1, hact _ k hk, add_zero, G.map_id] at h4
      exact (smul_eq_zero.1 h4.symm).resolve_right hx
    · exact c.eval_eq_zero (sub_ne_zero.2 hu) (Hom.mem h)
  · obtain ⟨u, rfl⟩ := FixedFlag.exists_eq_site hA
    obtain ⟨k, hk⟩ := c.exists_eq_map_one (w := u + -w) b
    let h : c.site w ⟶ c.site u := homOf (A := c.site w) (subset_refl _) (Hom.mem k) (by
      show u - w = u + -w - 0
      abel)
    refine ⟨h, hk.trans ?_⟩
    refine Eq.trans (map_congr ?_ c.one) (map_map r (Hom.up h (-w)) c.one).symm
    rw [comp_fn, up_fn, restrict_fn, map_one, one_mul]
    rfl
  · obtain ⟨u, rfl⟩ := FixedFlag.exists_eq_site hA
    refine hact (Hom.fn h) h ?_
    rw [(hy h).1 h1, map_zero, sub_zero]
    exact (DirectSum.decompose_of_mem_same (piece c.frames) (Hom.mem h)).symm

end Step

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q t : K}
  {e : (Site s ⥤ ModuleCat.{0} ℂ) → V}

/-- **An additive function on the coherent sheaves is determined by its values at the skyscraper
sheaves of the fixed points.** -/
theorem IsAdditive.eq_zero_of_forall_skyscraper (he : IsAdditive q t e)
    (hq : ∀ w : ℤ × ℤ, q ^ w.1 * t ^ w.2 = 1 → w = 0) (hq0 : q ≠ 0) (ht0 : t ≠ 0)
    (hsky : ∀ c : FixedFlag s, e c.skyscraper = 0) (hF : IsCoherent F) : e F = 0 := by
  classical
  suffices H : ∀ S : Set (FixedFlag s), S.Finite → ∀ F, IsCoherent F →
      (∀ d ∈ Sᶜ, VanishesAt F d) → e F = 0 from
    H Set.univ Set.finite_univ F hF fun d hd => absurd (Set.mem_univ d) hd
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun F hF h => he.eq_zero hF (hF.eq_zero_of_vanishesAt fun c => h c (by simp))
  | @insert c S hc _ ih =>
    intro F hF h
    refine eq_zero_of_skyscraper he (fun G hG hGU hGc => ih G hG fun d hd => ?_) hq hq0 ht0
      (Set.notMem_compl_iff.2 (Set.mem_insert c S)) (hsky c) hF h
    by_cases hdc : d = c
    · exact hdc ▸ hGc
    · exact hGU d fun h => (Set.mem_insert_iff.1 h).elim hdc hd

/-- **The classes of the skyscraper sheaves span the K-theory.** -/
theorem span_sheafClass_skyscraper (hq : ∀ w : ℤ × ℤ, q ^ w.1 * t ^ w.2 = 1 → w = 0) (hq0 : q ≠ 0)
    (ht0 : t ≠ 0) : Submodule.span K
      (Set.range fun c : FixedFlag s => sheafClass q t c.skyscraper) = ⊤ := by
  set S := Submodule.span K (Set.range fun c : FixedFlag s => sheafClass q t c.skyscraper)
  have he : IsAdditive q t fun F : Site s ⥤ ModuleCat.{0} ℂ => S.mkQ (sheafClass q t F) :=
    { eq_add := fun hF hG hH f g w h => by
        rw [(isAdditive_sheafClass s).eq_add hF hG hH f g w h, map_add]
      eq_smul := fun hF hG w i => by
        rw [(isAdditive_sheafClass s).eq_smul hF hG w i, map_smul] }
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨x, rfl⟩ := KTheory.mk_surjective _ _ x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single F a =>
    have h1 := he.eq_zero_of_forall_skyscraper hq hq0 ht0 (fun c =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨c, rfl⟩)) F.2
    have h2 := S.smul_mem a ((Submodule.Quotient.mk_eq_zero _).1 h1)
    rwa [sheafClass, dif_pos F.2, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at h2

end Supplements.HilbertKTheory

end
