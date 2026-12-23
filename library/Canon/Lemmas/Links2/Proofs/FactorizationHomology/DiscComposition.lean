import Canon.AlgebraicTopology.Operad.LittleDisks.Composition
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Composition

/-!
# Composition of configurations of round discs

The proof of excision for factorization homology composes configurations of round discs inside
`s` discs inside `r` discs, where a disc may be turned when it is put into another one. The
official operation is the composition `(f; g₁, …, g_k)` of the little discs operad, for discs that
are not turned. Hence the official operation is a special case of that of the proof: it is the case
of discs of the complex plane that are not turned, of one outer disc, and of smaller discs numbered
block by block, first those inside the first disc, then those inside the second disc, and so on.
Conversely, as long as no disc is turned, the discs of a composite of the proof that lie in a
common outer disc form an official composite, in whichever order they are listed.

## Main definitions and results

* `Published2.Links.FactorizationHomology.ofLittle`, `ofFamily`: configurations of little discs,
  and families of them, as configurations of the proof.
* `Published2.Links.FactorizationHomology.compConfig_ofFamily_ofLittle`: the two compositions
  agree.
* `Published2.Links.FactorizationHomology.isEmbedding_ofLittle`, `mem_range_ofLittle_iff`,
  `mem_range_ofFamily_iff`: which configurations of the proof these are.
* `Published2.Links.FactorizationHomology.Lists.compConfig`: the composites of the proof as
  official composites.
-/

noncomputable section

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology.Bridge Canon Operad

/-- A configuration of little discs in the unit disc of the plane, as a configuration of the proof
inside one disc: every disc is shrunk by its radius and not turned. -/
def ofLittle {k : ℕ} (c : LittleDiskConfig ℂ k) : DiscConfiguration k 1 where
  target _ := 0
  centre i := (c.1 i).centre
  scale i := (c.1 i).radius
  scale_ne_zero i := Complex.ofReal_ne_zero.2 (c.1 i).radius_pos.ne'
  inside i := by
    rw [Complex.norm_of_nonneg (c.1 i).radius_pos.le, add_comm]
    exact (c.1 i).radius_add_norm_le
  separated i j h _ := by
    rw [Complex.norm_of_nonneg (c.1 i).radius_pos.le, Complex.norm_of_nonneg (c.1 j).radius_pos.le]
    exact ((c.1 i).apart_iff (c.1 j)).1 (c.2 h)

/-- A family of configurations of little discs, one in each of `k` discs, as a configuration of the
proof: the smaller discs are numbered block by block. -/
def ofFamily {k : ℕ} (js : Fin k → ℕ) (d : ∀ i, LittleDiskConfig ℂ (js i)) :
    DiscConfiguration (∑ i, js i) k where
  target m := (finSigmaFinEquiv.symm m).1
  centre m := ((d (finSigmaFinEquiv.symm m).1).1 (finSigmaFinEquiv.symm m).2).centre
  scale m := ((d (finSigmaFinEquiv.symm m).1).1 (finSigmaFinEquiv.symm m).2).radius
  scale_ne_zero m := Complex.ofReal_ne_zero.2 (LittleDisk.radius_pos _).ne'
  inside m := by
    rw [Complex.norm_of_nonneg (LittleDisk.radius_pos _).le, add_comm]
    exact LittleDisk.radius_add_norm_le _
  separated m m' h h' := by
    rw [Complex.norm_of_nonneg (LittleDisk.radius_pos _).le,
      Complex.norm_of_nonneg (LittleDisk.radius_pos _).le]
    have hne : finSigmaFinEquiv.symm m ≠ finSigmaFinEquiv.symm m' :=
      fun e => h (finSigmaFinEquiv.symm.injective e)
    revert h' hne
    generalize finSigmaFinEquiv.symm m = x
    generalize finSigmaFinEquiv.symm m' = y
    obtain ⟨i, l⟩ := x
    obtain ⟨j, l'⟩ := y
    rintro rfl hne
    exact (LittleDisk.apart_iff _ _).1 ((d i).2 fun e => hne (Sigma.ext rfl (heq_of_eq e)))

/-- **The two compositions agree.** Let `c` be a configuration of `k` little discs of the plane and
`d i` a configuration of little discs for every `i`. The configuration of the proof that puts the
discs of all the `d i` into the discs of `c` is the official composition `(c; d₁, …, d_k)`. -/
theorem compConfig_ofFamily_ofLittle {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig ℂ k)
    (d : ∀ i, LittleDiskConfig ℂ (js i)) :
    compConfig (ofFamily js d) (ofLittle c) = ofLittle (LittleDiskConfig.comp js c d) := by
  refine DiscConfiguration.ext rfl ?_ ?_ <;> funext m
  · simp only [DiscConfiguration.comp, ofFamily, ofLittle, LittleDiskConfig.comp, LittleDisk.comp]
    rw [Complex.real_smul, add_comm]
  · simp only [DiscConfiguration.comp, ofFamily, ofLittle, LittleDiskConfig.comp, LittleDisk.comp]
    rw [Complex.ofReal_mul]

/-- A little disc of the plane with a given positive radius and a given centre. -/
private def disc (a : ℝ) (z : ℂ) (ha : 0 < a) (h : ‖z‖ + ‖(a : ℂ)‖ ≤ 1) : LittleDisk ℂ where
  radius := a
  centre := z
  radius_pos := ha
  radius_add_norm_le := by rwa [Complex.norm_of_nonneg ha.le, add_comm] at h
  radius_eq_one h := (not_subsingleton ℂ h).elim

/-- The configurations of the proof inside one disc that come from configurations of little discs
are exactly those in which no disc is turned. -/
theorem mem_range_ofLittle_iff {k : ℕ} (c : DiscConfiguration k 1) :
    c ∈ Set.range ofLittle ↔ ∀ i, ∃ a : ℝ, 0 < a ∧ c.scale i = a := by
  constructor
  · rintro ⟨c, rfl⟩ i
    exact ⟨_, (c.1 i).radius_pos, rfl⟩
  · intro h
    choose a ha hc using h
    refine ⟨⟨fun i => disc (a i) (c.centre i) (ha i) (hc i ▸ c.inside i), fun i j hij => ?_⟩, ?_⟩
    · refine (LittleDisk.apart_iff _ _).2 ?_
      have := c.separated i j hij (Subsingleton.elim _ _)
      rwa [hc, hc, Complex.norm_of_nonneg (ha i).le, Complex.norm_of_nonneg (ha j).le] at this
    · exact DiscConfiguration.ext (funext fun i => Subsingleton.elim _ _) rfl
        (funext fun i => (hc i).symm)

/-- The configurations of the proof that come from families of configurations of little discs are
exactly those in which no disc is turned and the discs are numbered block by block. -/
theorem mem_range_ofFamily_iff {k : ℕ} (js : Fin k → ℕ) (c : DiscConfiguration (∑ i, js i) k) :
    c ∈ Set.range (ofFamily js) ↔
      (∀ m, c.target m = (finSigmaFinEquiv.symm m).1) ∧ ∀ m, ∃ a : ℝ, 0 < a ∧ c.scale m = a := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨fun _ => rfl, fun m => ⟨_, LittleDisk.radius_pos _, rfl⟩⟩
  · rintro ⟨ht, h⟩
    choose a ha hc using h
    refine ⟨fun i => ⟨fun l => disc (a (finSigmaFinEquiv ⟨i, l⟩))
      (c.centre (finSigmaFinEquiv ⟨i, l⟩)) (ha _) (hc _ ▸ c.inside _), fun l l' hl => ?_⟩, ?_⟩
    · refine (LittleDisk.apart_iff _ _).2 ?_
      have := c.separated (finSigmaFinEquiv ⟨i, l⟩) (finSigmaFinEquiv ⟨i, l'⟩)
        (fun e => hl (by simpa using e)) (by simp [ht])
      rwa [hc, hc, Complex.norm_of_nonneg (ha _).le, Complex.norm_of_nonneg (ha _).le] at this
    · refine DiscConfiguration.ext (funext fun m => (ht m).symm) (funext fun m => ?_)
        (funext fun m => ?_)
      · exact congrArg c.centre (finSigmaFinEquiv.apply_symm_apply m)
      · refine Eq.trans ?_ (hc m).symm
        exact congrArg (fun m => (a m : ℂ)) (finSigmaFinEquiv.apply_symm_apply m)

/-- The configurations of little discs of the plane form a subspace of the configurations of the
proof inside one disc. -/
theorem isEmbedding_ofLittle (k : ℕ) :
    Topology.IsEmbedding (ofLittle : LittleDiskConfig ℂ k → DiscConfiguration k 1) := by
  have hp : Topology.IsInducing fun d : LittleDisk ℂ => (d.radius, d.centre) := ⟨rfl⟩
  have hi : Topology.IsInducing fun (c : LittleDiskConfig ℂ k) i =>
      ((c.1 i).radius, (c.1 i).centre) :=
    (Topology.IsInducing.piMap fun _ : Fin k => hp).comp Topology.IsInducing.subtypeVal
  have hd : Continuous fun c : DiscConfiguration k 1 => (c.target, c.centre, c.scale) :=
    continuous_induced_dom
  refine ⟨.of_comp (f := ofLittle) (g := fun c i => ((c.scale i).re, c.centre i)) ?_ ?_ hi,
    fun c c' h => ?_⟩
  · refine continuous_induced_rng.2 (continuous_const.prodMk (.prodMk ?_ ?_))
    · exact continuous_pi fun i => continuous_snd.comp ((continuous_apply i).comp hi.continuous)
    · exact continuous_pi fun i => Complex.continuous_ofReal.comp
        (continuous_fst.comp ((continuous_apply i).comp hi.continuous))
  · exact continuous_pi fun i => .prodMk
      (Complex.continuous_re.comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp hd))))
      ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp hd)))
  · refine Subtype.ext (funext fun i => LittleDisk.ext ?_ ?_)
    · exact Complex.ofReal_injective (congrFun (congrArg DiscConfiguration.scale h) i)
    · exact congrFun (congrArg DiscConfiguration.centre h) i

/-- The little discs `f 0, f 1, …` are the discs `a 0, a 1, …` of a configuration of the proof,
which are not turned. -/
def Lists {s r k : ℕ} (c : DiscConfiguration s r) (a : Fin k → Fin s)
    (f : LittleDiskConfig ℂ k) : Prop :=
  ∀ i, c.centre (a i) = (f.1 i).centre ∧ c.scale (a i) = (f.1 i).radius

/-- **The composites of the proof are official composites.** Let `f` list discs of `d`, and let
`g i` list discs of `c` inside the `i`-th of them. Then the official composition
`(f; g₁, …, g_k)` lists the corresponding discs of the configuration of the proof that puts the
discs of `c` into those of `d`. -/
theorem Lists.compConfig {q s r k : ℕ} {c : DiscConfiguration q s} {d : DiscConfiguration s r}
    {a : Fin k → Fin s} {f : LittleDiskConfig ℂ k} (hf : Lists d a f) {js : Fin k → ℕ}
    {b : ∀ i, Fin (js i) → Fin q} {g : ∀ i, LittleDiskConfig ℂ (js i)}
    (hg : ∀ i, Lists c (b i) (g i)) (hb : ∀ i l, c.target (b i l) = a i) :
    Lists (compConfig c d)
      (fun m => b (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2)
      (LittleDiskConfig.comp js f g) := by
  intro m
  obtain ⟨h₁, h₂⟩ := hf (finSigmaFinEquiv.symm m).1
  obtain ⟨h₃, h₄⟩ := hg (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2
  constructor
  · simp only [DiscConfiguration.comp, LittleDiskConfig.comp, LittleDisk.comp, hb, h₁, h₂, h₃]
    rw [Complex.real_smul, add_comm]
  · simp only [DiscConfiguration.comp, LittleDiskConfig.comp, LittleDisk.comp, hb, h₂, h₄]
    rw [Complex.ofReal_mul]

end Published2.Links.FactorizationHomology

end
