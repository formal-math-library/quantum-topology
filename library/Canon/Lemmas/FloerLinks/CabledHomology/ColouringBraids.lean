/-
Braid cobordisms in the lasagna algebra of colourings.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringTheory

/-!
# Braids permute colours

In the lasagna algebra of colourings a colouring of a cable is a colour for each strand, and the
cobordism of a geometric braid takes a function on colourings to its composite with the
permutation of the strands.  So here the braids act by the regular permutations of colours.

## Main results

* `FloerLinks.ColouringTheory.colours`: a colouring of a cable as colours of its strands.
* `FloerLinks.ColouringTheory.values_evaluate_braid`: the map of a braid cobordism.
* `FloerLinks.ColouringTheory.permute`: the action of the permutations of the copies.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set

noncomputable section

namespace FloerLinks.ColouringTheory

open Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Set E4 := sphere 0 1


variable {C : Type} [Finite C] {R : Type} [CommRing R] {m : ℕ}
  {L : Knot.Link (𝓡 3) S3 m} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The paths of strands of one component do not meet in the shell. -/
def NeverMeet (γ : Strand k → ℝ → ℂ) : Prop :=
  ∀ a b : Strand k, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, a.1 = b.1 → γ a ρ = γ b ρ → a = b

/-- The sheet of one strand in the shell. -/
def sheet (T : Knot.Tube L) (γ : Strand k → ℝ → ℂ) (a : Strand k) : Set E4 :=
  {x | ∃ t : ℝ, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, x = ρ • (T a.1 (t, γ a ρ) : E4)}

/-- A sheet of a continuous path is closed. -/
theorem isClosed_sheet (T : Knot.Tube L) {γ : Strand k → ℝ → ℂ} {a : Strand k}
    (hγ : Continuous (γ a)) : IsClosed (sheet T γ a) := by
  let g : ℝ × ℝ → E4 := fun q => q.2 • (T a.1 (q.1, γ a q.2) : E4)
  have hg : Continuous g := continuous_snd.smul (continuous_subtype_val.comp
    ((T.contMDiff a.1).continuous.comp (continuous_fst.prodMk (hγ.comp continuous_snd))))
  have e : sheet T γ a = g '' (Icc 0 (2 * Real.pi) ×ˢ Icc (1 / 2 : ℝ) 1) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨t, ρ, hρ, rfl⟩
      have h := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      refine ⟨(toIcoMod Real.two_pi_pos 0 t, ρ), ⟨⟨h.1, by simpa using h.2.le⟩, hρ⟩, ?_⟩
      show ρ • (T a.1 (toIcoMod Real.two_pi_pos 0 t, γ a ρ) : E4) = _
      have hp : Function.Periodic (fun s : ℝ => T a.1 (s, γ a ρ)) (2 * Real.pi) :=
        fun s => T.periodic _ s _
      rw [toIcoMod, zsmul_eq_mul]
      exact congrArg (fun p : S3 => ρ • (p : E4)) (hp.sub_int_mul_eq _)
    · rintro _ ⟨⟨t, ρ⟩, ⟨-, hρ⟩, rfl⟩
      exact ⟨t, ρ, hρ, rfl⟩
  rw [e]
  exact ((isCompact_Icc.prod isCompact_Icc).image hg).isClosed

/-- A point of the shell lies on the sheet of one strand only. -/
theorem sheet_unique (T : Knot.Tube L) {γ : Strand k → ℝ → ℂ} (hγ : NeverMeet γ) {a b : Strand k}
    {x : E4} (ha : x ∈ sheet T γ a) (hb : x ∈ sheet T γ b) : a = b := by
  obtain ⟨t, ρ, hρ, rfl⟩ := ha
  obtain ⟨s, ρ', hρ', e⟩ := hb
  have hn : ∀ (r : ℝ) (p : S3), 0 < r → ‖r • (p : E4)‖ = r := fun r p hr => by
    simp [norm_smul, abs_of_pos hr]
  obtain rfl : ρ = ρ' := by
    have := congrArg norm e
    rwa [hn _ _ (by linarith [hρ.1]), hn _ _ (by linarith [hρ'.1])] at this
  have e' := smul_right_injective E4 (by linarith [hρ.1] : ρ ≠ 0) e
  obtain ⟨hi, hw, -⟩ := T.injective (Subtype.ext e')
  exact hγ a b ρ hρ hi hw

/-- **The strands of moving cylinders as a locally constant label.** -/
theorem exists_strandLabel (T : Knot.Tube L) {γ : Strand k → ℝ → ℂ}
    (hc : ∀ a, Continuous (γ a)) (hγ : NeverMeet γ) :
    ∃ f : LocallyConstant (strandCylinders T γ) (Strand k),
      ∀ (a : Strand k) (x : strandCylinders T γ), (x : E4) ∈ sheet T γ a → f x = a := by
  classical
  have hex : ∀ x : strandCylinders T γ, ∃ a, (x : E4) ∈ sheet T γ a := fun x => x.2
  choose f hf using hex
  refine ⟨⟨f, (IsLocallyConstant.iff_isOpen_fiber).2 fun a => ?_⟩, fun a x hx => ?_⟩
  · have e : f ⁻¹' {a} = (⋃ b : {b : Strand k // b ≠ a},
        (Subtype.val ⁻¹' sheet T γ b : Set (strandCylinders T γ)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Subtype.exists,
        not_exists]
      exact ⟨fun h b hb hx => hb ((sheet_unique T hγ hx (hf x)).trans h), fun h => by
        by_contra hne
        exact h (f x) hne (hf x)⟩
    rw [e]
    exact (isClosed_iUnion_of_finite fun b =>
      (isClosed_sheet T (hc _)).preimage continuous_subtype_val).isOpen_compl
  · exact sheet_unique T hγ (hf x) hx

/-- A point of a strand lies on the cable. -/
theorem strandCurve_mem (T : Knot.Tube L) (a : Strand k) (t : ℝ) :
    strandCurve T a t ∈ (cable T k).carrier :=
  ⟨_, ⟨a, t, 1, one_pos, rfl⟩, rfl⟩

/-- Every point of the cable lies on a strand. -/
theorem exists_strandCurve_eq (T : Knot.Tube L) (p : (cable T k).carrier) :
    ∃ (a : Strand k) (t : ℝ), p = ⟨strandCurve T a t, strandCurve_mem T a t⟩ := by
  obtain ⟨p, v, ⟨a, t, c, -, rfl⟩, rfl⟩ := p
  exact ⟨a, t, rfl⟩

omit [Finite C] in
/-- A colouring is constant along a strand. -/
theorem apply_strandCurve (T : Knot.Tube L) (c : LocallyConstant (cable T k).carrier C)
    (a : Strand k) (t : ℝ) :
    c ⟨strandCurve T a t, strandCurve_mem T a t⟩ = c ⟨strandCurve T a 0, strandCurve_mem T a 0⟩ := by
  let l : ℝ → (cable T k).carrier := fun s => ⟨strandCurve T a s, strandCurve_mem T a s⟩
  have hl : Continuous l := ((T.contMDiff a.1).continuous.comp
    ((continuous_const.mul continuous_id).prodMk continuous_const)).subtype_mk _
  exact c.isLocallyConstant.apply_eq_of_isPreconnected (isPreconnected_range hl)
    (mem_range_self t) (mem_range_self 0)

omit [Finite C] in
/-- **A colouring of a cable is a colour for each strand.** -/
theorem colours_bijective (T : Knot.Tube L) :
    Function.Bijective fun (c : LocallyConstant (cable T k).carrier C) (a : Strand k) =>
      c ⟨strandCurve T a 0, strandCurve_mem T a 0⟩ := by
  constructor
  · intro c c' h
    ext p
    obtain ⟨a, t, rfl⟩ := exists_strandCurve_eq T p
    rw [apply_strandCurve T c, apply_strandCurve T c']
    exact congrFun h a
  · intro χ
    obtain ⟨f, hf⟩ := exists_strandLabel T (γ := fun (a : Strand k) _ => a.point)
      (fun _ => continuous_const) fun a b _ _ hi he => Strand.point_injective hi he
    let j : C((cable T k).carrier, strandCylinders T fun (a : Strand k) _ => a.point) :=
      restriction Subtype.val continuous_subtype_val fun p hp => by
        obtain ⟨a, t, e⟩ := exists_strandCurve_eq T ⟨p, hp⟩
        refine ⟨a, a.direction * t, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
        rw [one_smul]
        exact congrArg (fun q : S3 => (q : E4)) (congrArg Subtype.val e)
    refine ⟨(f.comap j).map χ, funext fun a => congrArg χ (hf a _ ?_)⟩
    exact ⟨a.direction * 0, 1, ⟨by norm_num, le_rfl⟩, (one_smul ℝ _).symm⟩

/-- The colours of the strands given by a colouring of the cable. -/
def colours (T : Knot.Tube L) : LocallyConstant (cable T k).carrier C ≃ (Strand k → C) :=
  Equiv.ofBijective _ (colours_bijective T)

/-- The colouring with the colours moved by a permutation of the copies: the strand `a` gets
the colour of its image. -/
def relabel (T : Knot.Tube L) (σ : CablePerm k) :
    LocallyConstant (cable T k).carrier C ≃ LocallyConstant (cable T k).carrier C :=
  (colours T).trans ((Equiv.arrowCongr σ.onStrands.symm (Equiv.refl C)).trans (colours T).symm)

omit [Finite C] in
theorem colours_relabel (T : Knot.Tube L) (σ : CablePerm k)
    (c : LocallyConstant (cable T k).carrier C) (a : Strand k) :
    colours T (relabel T σ c) a = colours T c (σ.onStrands a) := by
  simp [relabel, Equiv.arrowCongr]

/-- **The sum over colourings of a braid cobordism is the relabelling.** -/
theorem stateSum_braid {T : Knot.Tube L} {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    (u : LocallyConstant (cable T k).carrier C → R) (c : LocallyConstant (cable T k).carrier C) :
    stateSum E (fun _ => u) c = u (relabel T b.perm c) := by
  obtain ⟨hball, hc, -⟩ := hE
  obtain ⟨hs, hend, -, hmeet⟩ := b.isBraidPath
  obtain ⟨f, hf⟩ := exists_strandLabel T (fun a => (hs a).continuous) hmeet
  let χ : Strand k → C := fun a => colours T c (b.perm.onStrands a)
  let g : LocallyConstant E.surface.carrier C :=
    (f.comap (⟨Set.MapsTo.restrict id _ _ hc.subset, continuous_id.restrict _⟩ :
      C(E.surface.carrier, strandCylinders T b.path))).map χ
  have hg : ∀ (a : Strand k) (x : E.surface.carrier), (x : E4) ∈ sheet T b.path a → g x = χ a :=
    fun a x hx => congrArg χ (hf a _ hx)
  have hfst : ∀ a : Strand k, (b.perm.onStrands a).1 = a.1 := fun a => rfl
  have hdir : ∀ a : Strand k, (b.perm.onStrands a).direction = a.direction := fun a => by
    obtain ⟨i, j | j⟩ := a <;> rfl
  have htop : ∀ (a : Strand k) (t : ℝ), (strandCurve T (b.perm.onStrands a) t : E4) =
      (1 : ℝ) • (T a.1 (a.direction * t, b.path a 1) : E4) := fun a t => by
    rw [one_smul, (hend a).2, strandCurve, hdir, hfst]
  have hout : ∀ (k' : LocallyConstant E.surface.carrier C) (a : Strand k) (t : ℝ),
      out E k' ⟨strandCurve T (b.perm.onStrands a) t, strandCurve_mem T _ t⟩ =
        k' ⟨(1 : ℝ) • (T a.1 (a.direction * t, b.path a 1) : E4),
          htop a t ▸ mapsTo_out E (strandCurve_mem T _ t)⟩ :=
    fun k' a t => congrArg k' (Subtype.ext (htop a t))
  have hgout : out E g = c := by
    ext p
    obtain ⟨a', t, rfl⟩ := exists_strandCurve_eq T p
    obtain ⟨a, rfl⟩ := b.perm.onStrands.surjective a'
    rw [hout, hg a _ ⟨_, 1, ⟨by norm_num, le_rfl⟩, rfl⟩, apply_strandCurve]
    rfl
  have huniq : ∀ k' ∈ extensions E c, k' = g := fun k' hk' => by
    ext ⟨x, hx⟩
    obtain ⟨a, t, ρ, hρ, rfl⟩ := hc.subset hx
    let l : Icc (1 / 2 : ℝ) 1 → E.surface.carrier := fun r =>
      ⟨(r : ℝ) • (T a.1 (t, b.path a r) : E4), hc.symm.subset ⟨a, t, r, r.2, rfl⟩⟩
    have : PreconnectedSpace (Icc (1 / 2 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hl : Continuous l := (continuous_subtype_val.smul (continuous_subtype_val.comp
      ((T.contMDiff a.1).continuous.comp (continuous_const.prodMk
        ((hs a).continuous.comp continuous_subtype_val))))).subtype_mk _
    have h1 := k'.isLocallyConstant.apply_eq_of_isPreconnected (isPreconnected_range hl)
      (mem_range_self ⟨ρ, hρ⟩) (mem_range_self ⟨1, by norm_num, le_rfl⟩)
    refine h1.trans (Eq.trans ?_ (hg a _ ⟨t, ρ, hρ, rfl⟩).symm)
    have hd : a.direction * (a.direction * t) = t := by
      rcases a.direction_eq with h | h <;> simp [h]
    have e := hout k' a (a.direction * t)
    rw [(mem_extensions E).1 hk', apply_strandCurve] at e
    refine Eq.trans (congrArg k' (Subtype.ext ?_)) e.symm
    exact congrArg (fun s => (1 : ℝ) • (T a.1 (s, b.path a 1) : E4)) hd.symm
  rw [stateSum, Finset.eq_singleton_iff_unique_mem.2 ⟨(mem_extensions E).2 hgout, huniq⟩,
    Finset.sum_singleton, Fintype.prod_unique]
  congr 1
  refine (colours T).injective (funext fun a => ?_)
  rw [colours_relabel]
  refine hg a _ ⟨a.direction * 0, 1 / 2, ⟨le_rfl, by norm_num⟩, ?_⟩
  rw [(hend a).1]
  exact hball _ (sphere_subset_closedBall (strandCurve T a 0).2)

/-- **The map of a braid cobordism on values.** -/
theorem values_evaluate_braid {T : Knot.Tube L} {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d) (c : LocallyConstant (cable T k).carrier C) :
    values C R (cable T k) (E.surface.degree 1 fun _ => d)
        ((colouringTheory C R).evaluate E (fun _ => d) fun _ => v) c =
      values C R (cable T k) d v (relabel T b.perm c) :=
  (congrFun (values_evaluation E (fun _ => d) fun _ => v) c).trans (stateSum_braid hE _ c)

variable (C R) in
/-- The permutations of the copies act by moving colours. -/
def permute (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    CablePerm k →* ∀ d : ℤ × ℤ,
      (colouringTheory C R).space (cable T k) d ≃ₗ[R] (colouringTheory C R).space (cable T k) d :=
  MonoidHom.mk' (fun σ d => LinearEquiv.funCongrLeft R (ConstantTheory.Line R d) (relabel T σ))
    fun σ τ => funext fun d => LinearEquiv.ext fun x => funext fun c =>
      congrArg x ((colours T).injective (funext fun a => by
        simp only [colours_relabel]
        obtain ⟨i, j | j⟩ := a <;> rfl))

/-- **The braid cobordisms act by these permutations.** -/
theorem of_evaluate_braid {T : Knot.Tube L} {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d) :
    DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p)
        (E.surface.degree 1 fun _ => d)
        ((colouringTheory C R).evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p) d
        (permute C R T k b.perm d v) :=
  of_eq_of_values_eq (funext fun c => values_evaluate_braid hE d v c)

omit [Finite C] in
/-- **Permutations are seen**: with injectively coloured strands, two permutations that differ on a
strand move some class to different ones. -/
theorem exists_values_ne [Nontrivial R] (T : Knot.Tube L) (χ : Strand k → C)
    (hχ : Function.Injective χ) {σ τ : CablePerm k} {a : Strand k}
    (ha : σ.onStrands a ≠ τ.onStrands a) :
    ∃ (x : Part C R (cable T k) 0) (c : LocallyConstant (cable T k).carrier C),
      values C R (cable T k) 0 x (relabel T σ c) ≠ values C R (cable T k) 0 x (relabel T τ c) := by
  classical
  let c := (colours T).symm χ
  refine ⟨fun c' => ConstantTheory.scalar R 0 (if c' = relabel T σ c then 1 else 0), c, ?_⟩
  have hne : relabel T τ c ≠ relabel T σ c := fun e => ha (hχ (by
    have := congrFun (congrArg (colours T) e) a
    rw [colours_relabel, colours_relabel] at this
    simpa [c] using this.symm))
  rw [values_apply, values_apply, ConstantTheory.coefficient_scalar,
    ConstantTheory.coefficient_scalar, if_pos rfl, if_neg hne]
  exact one_ne_zero

end FloerLinks.ColouringTheory

end
