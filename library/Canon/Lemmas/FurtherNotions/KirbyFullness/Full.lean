/-
Every relative 2-handlebody realises a normal form, up to 2-equivalence.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.FromBuilt
import Canon.Lemmas.FurtherNotions.KirbyFullness.AllHandles
import Canon.Lemmas.FurtherNotions.KirbyFullness.Feet
import Canon.Lemmas.FurtherNotions.KirbyFullness.Fixed
import Canon.Lemmas.FurtherNotions.KirbyFullness.Legs
import Canon.Lemmas.FurtherNotions.KirbyFullness.SingleFans
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FromBands

/-!
# Every relative 2-handlebody realises a normal form

Every relative 2-handlebody is 2-equivalent to one of which exactly one 2-handle runs over each
handle of `M_{s,t}`, and only once.  Such a relative 2-handlebody is isotopic to one in standard
form.  So it realises a normal form, and this normal form is fixed by the identity diagrams.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.exists_realises_twoEquivalent`
-/

open Set Function Metric Skein Skein.Fibred CategoryTheory Kirby
open FurtherNotions.KirbyFullness FurtherNotions.KirbyHandles
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t n : ℕ} {h : ℝ}

/-- The 1-handles of a relative 2-handlebody are as many as those of some standing row. -/
theorem OneHandlebody.exists_equiv_standing (V : OneHandlebody s t) (hh : 2 < h) :
    ∃ m, Nonempty (V.handles ≃ (standingBase s m t hh).handles) := by
  have hfin : Finite V.handles := (V.isFeet.finite.subset fun _ => V.mem_feet).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V.handles
  refine ⟨m, ⟨e.trans (Equiv.ofBijective
    (fun i => ⟨standardFoot (s + i) (1 / 2), i, i.2, rfl⟩) ⟨fun i j hij => ?_, ?_⟩)⟩⟩
  · have h1 := congrFun (congrFun (congrArg Subtype.val hij) false) 0
    have h2 := congrArg (fun p : Space => p 0) h1
    simp [standardFoot] at h2
    exact Fin.ext h2
  · rintro ⟨_, i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

namespace Handlebody

/-- A relative 2-handlebody is isotopic to one with standing 1-handles. -/
theorem exists_isIsotopic_standing (W : Handlebody s t) (hh : 2 < h) :
    ∃ m L, W.IsIsotopic ⟨standingBase s m t hh, L⟩ := by
  obtain ⟨m, ⟨e⟩⟩ := W.exists_equiv_standing hh
  exact ⟨m, W.exists_isIsotopic _ e⟩

/-- The same for relative 2-handlebodies that run singly. -/
theorem IsSingle.exists_isIsotopic_standing {W : Handlebody s t}
    {b : Fin n → ℝ × ℝ → W.region.Front} {i : Fin s ⊕ Fin t → Fin n} (hW : W.IsSingle b i)
    (hh : 2 < h) : ∃ m L b', W.IsIsotopic ⟨standingBase s m t hh, L⟩ ∧
      IsSingle ⟨standingBase s m t hh, L⟩ b' i := by
  obtain ⟨m, ⟨e⟩⟩ := W.exists_equiv_standing hh
  obtain ⟨F, hF, hFe⟩ := OneHandlebody.exists_isFaceIsotopy e
  have hc : W.toOneHandlebody.IsCarriedTo (standingBase s m t hh) (F 1) :=
    ⟨fun φ hφ => ⟨_, (e ⟨φ, hφ⟩).2, hFe ⟨φ, hφ⟩⟩, fun φ' hφ' =>
      ⟨_, (e.symm ⟨φ', hφ'⟩).2, by simpa using hFe (e.symm ⟨φ', hφ'⟩)⟩⟩
  exact ⟨m, _, _, W.isIsotopic_carryTo _ hF hc, hW.carryTo _ hF hc⟩

end Handlebody

/-- On every handle of `M_{s,t}` the middle leg of the standard form meets the first foot. -/
theorem exists_leg_mem (hh : 2 < h) (m : ℕ) (k : ℕ → ℕ) (x : Fin s ⊕ Fin t) : ∃ v ∈ shell,
    (standingBase s m t hh).baseFoot x false v ∈ (standingBase s m t hh).region.outside ∧
      (standingBase s m t hh).baseFoot x false v ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 := by
  have key : ∀ (e : Stand s m t) (v : Space), ‖v‖ = 1 → v 0 = 0 → 0 < e.side * v 2 →
      standardFoot e.number (e.level h) false v ∈ (standingBase s m t hh).region.outside := by
    intro e v hv h0 h2
    have h3 := abs_le.1 ((PiLp.norm_apply_le v 2).trans_eq hv)
    have h4 := standardFoot_apply_two e.number (e.level h) false v
    obtain ⟨h5, h6⟩ := column_free (p := standardFoot e.number (e.level h) false v) hh e false
      (by simp [standardFoot, h0]) (by rw [h4]; linarith) (by
        rw [h4]
        have h7 := abs_le.1 (((abs_mul e.side (v 2)).trans_le
          (by rw [e.abs_side, one_mul])).trans (abs_le.2 h3))
        linarith)
    refine ⟨h5, fun h7 => ?_⟩
    simp only [mem_iUnion] at h7
    obtain ⟨ψ, hψ, c, w, hw, e1⟩ := h7
    obtain ⟨rfl, rfl⟩ := h6 ψ hψ c w (closedBall_subset_closedBall (by norm_num) hw) e1
    rw [standardFoot_injective _ _ _ e1, mem_closedBall_zero_iff, hv] at hw
    norm_num at hw
  have h0 : offset 1 0 = 0 := by norm_num [offset]
  have hmem : ∀ i : ℕ, (!₂[2 * (i : ℝ) + 1 / 2, 0, 1 / 8] : Space) ∈ legs i 1 0 := fun i =>
    ⟨show (0 : ℝ) < 1 / 8 by norm_num, by simp, 0, one_pos, Or.inl (by simp [h0])⟩
  obtain j | j := x
  · have e : standardFoot j 0 false (EuclideanSpace.single 2 1) =
        !₂[2 * (j : ℝ) + 1 / 2, 0, 1 / 8] := by
      simp [standardFoot]
    refine ⟨EuclideanSpace.single 2 1, ⟨by norm_num, by norm_num⟩,
      key (.inl j) _ (by simp) (by simp) (by simp [Stand.side]),
      Or.inl ⟨?_, Or.inl ⟨j, j.2, ?_⟩⟩⟩ <;>
    simp only [OneHandlebody.baseFoot, Sum.elim_inl, e]
    · show (1 / 8 : ℝ) ≤ 1
      norm_num
    · exact hmem j
  · have e : standardFoot j h false (EuclideanSpace.single 2 (-1)) =
        !₂[2 * (j : ℝ) + 1 / 2, 0, h - 1 / 8] := by
      simp [standardFoot]
      ring
    refine ⟨EuclideanSpace.single 2 (-1), ⟨by norm_num, by norm_num⟩,
      key (.inr (.inr j)) _ (by simp) (by simp) (by simp [Stand.side]), Or.inr ⟨?_, j, j.2, ?_⟩⟩ <;>
    simp only [OneHandlebody.baseFoot, Sum.elim_inr, standingBase, e]
    · show h - 1 ≤ h - 1 / 8
      linarith
    · have e1 : h - (h - 1 / 8) = 1 / 8 := by ring
      have e2 := hmem j
      rw [← e1] at e2
      exact e2

/-- **Standard forms of relative 2-handlebodies that run singly** have normal forms that are fixed
by the identity diagrams. -/
theorem closure_toHom_eq_of_cores {m : ℕ} {k : ℕ → ℕ} {hh : 2 < h} {n' : ℕ}
    {b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front}
    {b' : Fin n' → ℝ × ℝ → (standingBase s m t hh).region.Front} (hb : IsBandFamily (𝓡 3) b)
    (hb' : IsBandFamily (𝓡 3) b')
    (hcore : (⋃ j, range fun r => b j (r, 0)) = ⋃ j, range fun r => b' j (r, 0))
    {i : Fin s ⊕ Fin t → Fin n} (hi : Function.Injective i)
    (hown : ∀ x j q, |q.2| ≤ 1 → ∀ v ∈ shell, (standingBase s m t hh).baseFoot x false v ∈
      (standingBase s m t hh).region.trace {b j q} → j = i x)
    {w : ℝ} (hlegs : (standingBase s m t hh).region.FollowsLegs s m t k h w b)
    {L : FramedLink (𝓡 3) (standingBase s m t hh).region.Front} (hL : (L : Set _) = bandSet b')
    {x : NormalForm (2 * s) (2 * t)} (hx : x.Realises ⟨standingBase s m t hh, L⟩) :
    idClass s ≫ x.toHom ≫ idClass t = x.toHom := by
  choose v hv hout hleg using exists_leg_mem (s := s) (t := t) hh m k
  have h1 : ∀ x, ∃ r, b (i x) (r, 0) =
      (standingBase s m t hh).region.toFront ⟨_, hout x⟩ := fun x => by
    obtain ⟨j, r, h⟩ := hlegs.exists_core _ (hout x) (hleg x)
    obtain rfl := hown x j (r, 0) (by simp) (v x) (hv x) h
    exact ⟨r, h.2.symm⟩
  have h2 : ∀ x, ∃ l r, b' l (r, 0) = (standingBase s m t hh).region.toFront ⟨_, hout x⟩ :=
    fun x => by
      obtain ⟨r, h⟩ := h1 x
      have h3 : b (i x) (r, 0) ∈ ⋃ j, range fun r => b' j (r, 0) :=
        hcore ▸ mem_iUnion.2 ⟨i x, r, rfl⟩
      obtain ⟨l, r', h4⟩ := mem_iUnion.1 h3
      exact ⟨l, r', h4.trans h⟩
  choose l r hr using h2
  refine closure_toHom_eq_of_realises hx hb' hL (i := l) (fun x y hxy => ?_) fun x =>
    ⟨false, v x, mem_closedBall_of_mem_shell (hv x), hout x, (r x, 0), ⟨mem_univ _, by simp⟩, hr x⟩
  obtain ⟨j, hj⟩ := (isCoreSystem_of_isBandFamily hb).exists_range_subset
    (isCoreSystem_of_isBandFamily hb') hcore.ge (l x)
  have h3 : ∀ y, l y = l x → j = i y := fun y hy => by
    obtain ⟨r', h4⟩ := hj ⟨r y, rfl⟩
    exact hown y j (r', 0) (by simp) (v y) (hv y) ⟨hout y, ((hr y).symm.trans
      (by rw [hy]; exact h4.symm))⟩
  exact hi ((h3 x rfl).symm.trans (h3 y hxy.symm))

/-- **A relative 2-handlebody that runs singly over `M_{s,t}` realises a normal form**, up to
isotopy, and this normal form is fixed by the identity diagrams. -/
theorem Handlebody.IsSingle.exists_realises {W : Handlebody s t}
    {b : Fin n → ℝ × ℝ → W.region.Front} {i : Fin s ⊕ Fin t → Fin n} (hW : W.IsSingle b i) :
    ∃ (x : NormalForm (2 * s) (2 * t)) (W' : Handlebody s t),
      idClass s ≫ x.toHom ≫ idClass t = x.toHom ∧ x.Realises W' ∧ W.TwoEquivalent W' := by
  have hh : (2 : ℝ) < 4 := by norm_num
  have hiso : ∀ {W W' : Handlebody s t}, W.IsIsotopic W' → W.TwoEquivalent W' := fun h =>
    .rel _ _ (Or.inl h)
  obtain ⟨m, L, b₁, h1, hs⟩ := hW.exists_isIsotopic_standing hh
  obtain ⟨w, g, k, L₂, hw, -, hb₂, hL₂, h2, hf, hk, hown⟩ :=
    exists_runsStraight_of_isSingle hs rfl (by norm_num [standingBase])
  have mem_baseFoot : ∀ x, (standingBase s m t hh).baseFoot x ∈
      (standingBase s m t hh).region.feet := fun x => by
    obtain x | x := x
    · exact Or.inl (Or.inl ⟨x, x.2, rfl⟩)
    · exact Or.inr ⟨x, x.2, rfl⟩
  -- the legs of the standard form
  obtain ⟨F, hF, hc, width, hrest, hlegs⟩ := Handlebody.HasFans.exists_followsLegs
    (W := ⟨standingBase s m t hh, L₂⟩) (m := m) rfl hf hb₂ hw le_rfl
    (fun j hj => hk (.inl ⟨j, hj⟩)) fun j hj => hk (.inr ⟨j, hj⟩)
  have hE := hc.isEmbedding hF
  have hb₃ : IsBandFamily (𝓡 3) fun j q => hE.map (g (thinBand w b₁ j q)) :=
    hb₂.comp_of_injOn hE.contMDiff_map hE.injective_map.injOn
      (fun x _ => hE.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint
  have h3 := Handlebody.isIsotopic_carryTo ⟨standingBase s m t hh, L₂⟩ _ hF hc
  obtain ⟨a, c, S, L₄, n₄, b₄, h4, hS, hb₄, hL₄, hcore⟩ := hlegs.exists_isBuiltFrom
    (L := (Handlebody.carryTo ⟨standingBase s m t hh, L₂⟩ (standingBase s m t hh) hF hc).link) hb₃
    le_rfl ((congrArg (hE.map '' ·) hL₂).trans (bandSet_comp hE.map _).symm)
  obtain ⟨x, hx⟩ := hS.exists_realises
  refine ⟨x, _, closure_toHom_eq_of_cores (hh := hh) hb₃ hb₄ hcore hs.injective
    (fun x j q hq v hv hj => hown x j q hq v hv
      ((hrest _ (mem_baseFoot x) _ v (mem_closedBall_of_mem_shell hv) _).1 hj)) hlegs hL₄ hx, hx,
    (hiso h1).trans _ _ _ ((hiso (Or.inr ⟨L₂, h2, rfl⟩)).trans _ _ _
      ((hiso h3).trans _ _ _ (hiso (Or.inr ⟨L₄, h4, rfl⟩))))⟩

/-- **Every relative 2-handlebody realises a normal form**, up to 2-equivalence, and this normal
form is fixed by the identity diagrams. -/
theorem Handlebody.exists_realises_twoEquivalent (W : Handlebody s t) :
    ∃ (x : NormalForm (2 * s) (2 * t)) (W' : Handlebody s t),
      idClass s ≫ x.toHom ≫ idClass t = x.toHom ∧ x.Realises W' ∧ W.TwoEquivalent W' := by
  have hh : (2 : ℝ) < 4 := by norm_num
  have hiso : ∀ {W W' : Handlebody s t}, W.IsIsotopic W' → W.TwoEquivalent W' := fun h =>
    .rel _ _ (Or.inl h)
  obtain ⟨m, L, h1⟩ := W.exists_isIsotopic_standing hh
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨w, g, k, L₁, hw, -, -, -, hL₁, h2, hf⟩ := exists_runsStraight_standard
    (W := ⟨standingBase s m t hh, L⟩) rfl (by norm_num [standingBase]) hb hL
  obtain ⟨W₂, n₂, b₂, i, h3, hW₂⟩ :=
    Handlebody.HasFans.exists_isSingle (L := L₁) (fun φ hφ => (hf φ hφ).1) hw hL₁
  obtain ⟨x, W', hx, hxW, h4⟩ := hW₂.exists_realises
  exact ⟨x, W', hx, hxW, (hiso h1).trans _ _ _ ((hiso (Or.inr ⟨L₁, h2, rfl⟩)).trans _ _ _
    (h3.trans _ _ _ h4))⟩

end FurtherNotions.RelativeHandlebody
