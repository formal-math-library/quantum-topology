/-
Homeomorphisms of space-time that make a surface with one saddle flat.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Strip

/-!
# Flattenings of surfaces with one saddle

A surface with one saddle is flattened to the product of its first link, a strip and the product of
its last link, by a homeomorphism that is the identity at first and outside a compact set.  If the
curve of the saddle is cut at first, then one sees the surface backwards in time.

## Main definitions

* `IsFlattening C J b Ψ ψ K`: the homeomorphism `Ψ` makes the surface `C` flat.

## Main results

* `Opening.isFlattening`, `Opening.isFlattening_reverse`: the two kinds of saddles.
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg

variable {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

/-- The homeomorphism `Ψ` of `V × ℝ` makes the set `C`, which begins with `J`, flat: it is the
identity at the times `t ≤ 0` and outside the compact set `K`, keeps the times `t ≥ 1`, where it is
`ψ`, and carries `C` to the trace of the strip `b`. -/
structure IsFlattening (C : Set (V × ℝ)) (J : Set V) (b : ℝ × ℝ → V) (Ψ : V × ℝ ≃ₜ V × ℝ)
    (ψ : V ≃ₜ V) (K : Set V) : Prop where
  isCompact : IsCompact K
  early : ∀ x, ∀ t ≤ 0, Ψ (x, t) = (x, t)
  late : ∀ x t, 1 ≤ t → Ψ (x, t) = (ψ x, t)
  far : ∀ x ∉ K, ∀ t, Ψ (x, t) = (x, t)
  image : Ψ '' C = stripTrace J b
  mem_iff : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b p ∈ J ↔ |p.1| = 1

/-- The trace of a strip in other coordinates. -/
theorem stripTrace_image (c : V ≃ₜ W) (J : Set V) (b : ℝ × ℝ → V) :
    c.prodCongr (Homeomorph.refl ℝ) '' stripTrace J b = stripTrace (c '' J) (c ∘ b) := by
  ext w
  obtain ⟨w, rfl⟩ := (c.prodCongr (Homeomorph.refl ℝ)).surjective w
  rw [(c.prodCongr (Homeomorph.refl ℝ)).injective.mem_set_image]
  simp only [stripTrace, image_comp, mem_ofPred_eq, mem_union, mem_sdiff,
    Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd, c.injective.mem_set_image]
  rfl

/-- The trace of a strip seen backwards in time, and carried back to its end. -/
theorem stripTrace_reverse {J : Set V} {b : ℝ × ℝ → V} (φ : V ≃ₜ V)
    (hb : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b p ∈ J ↔ |p.1| = 1) :
    {w : V × ℝ | (φ w.1, 1 - w.2) ∈ stripTrace J b} =
      stripTrace {x | φ x ∈ J \ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪ b '' Icc (-1) 1 ×ˢ {-1, 1}}
        (fun p => φ.symm (b (p.2, p.1))) := by
  have h0 : ∀ v : ℝ, v ∈ ({-1, 1} : Set ℝ) ↔ |v| = 1 := fun v => by
    rw [abs_eq zero_le_one, or_comm, mem_insert_iff, mem_singleton_iff]
  have h1 : ∀ x, x ∈ (fun p : ℝ × ℝ => φ.symm (b (p.2, p.1))) '' Icc (-1) 1 ×ˢ Icc (-1) 1 ↔
      φ x ∈ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 := fun x => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, (φ.apply_symm_apply _).symm⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨(p.2, p.1), ⟨hp.2, hp.1⟩, φ.symm_apply_eq.2 h⟩
  have h2 : ∀ x, x ∈ (fun p : ℝ × ℝ => φ.symm (b (p.2, p.1))) '' Icc (-1) 1 ×ˢ {-1, 1} ↔
      φ x ∈ J ∧ φ x ∈ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 := fun x => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h3 : (p.2, p.1) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨abs_le.1 ((h0 _).1 hp.2).le, hp.1⟩
      rw [φ.apply_symm_apply]
      exact ⟨(hb _ h3).2 ((h0 _).1 hp.2), _, h3, rfl⟩
    · rintro ⟨h, p, hp, h'⟩
      exact ⟨(p.2, p.1), ⟨hp.2, (h0 _).2 ((hb p hp).1 (h' ▸ h))⟩, φ.symm_apply_eq.2 h'⟩
  have h3 : b '' Icc (-1) 1 ×ˢ {-1, 1} ⊆ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 :=
    image_mono fun p hp => ⟨hp.1, abs_le.1 ((h0 _).1 hp.2).le⟩
  ext ⟨x, t⟩
  have h4 := @h3 (φ x)
  simp only [stripTrace, mem_ofPred_eq, mem_union, mem_sdiff, h1, h2]
  generalize (φ x ∈ b '' Icc (-1) 1 ×ˢ Icc (-1) 1) = P at *
  generalize (φ x ∈ b '' Icc (-1) 1 ×ˢ {-1, 1}) = Q at *
  generalize (φ x ∈ J) = R at *
  grind

omit [TopologicalSpace V] in
/-- The trace of a strip begins with the set. -/
theorem mem_stripTrace_zero {J : Set V} {b : ℝ × ℝ → V} {x : V} :
    (x, 0) ∈ stripTrace J b ↔ x ∈ J := by
  simp [stripTrace]

/-- The same in other coordinates. -/
theorem IsFlattening.conj {C : Set (V × ℝ)} {J : Set V} {b : ℝ × ℝ → V} {Ψ : V × ℝ ≃ₜ V × ℝ}
    {ψ : V ≃ₜ V} {K : Set V} (h : IsFlattening C J b Ψ ψ K) (c : V ≃ₜ W) :
    IsFlattening (c.prodCongr (Homeomorph.refl ℝ) '' C) (c '' J) (c ∘ b)
      ((c.prodCongr (Homeomorph.refl ℝ)).symm.trans (Ψ.trans (c.prodCongr (Homeomorph.refl ℝ))))
      (c.symm.trans (ψ.trans c)) (c '' K) := by
  refine ⟨h.isCompact.image c.continuous, fun x t ht => ?_, fun x t ht => ?_, fun x hx t => ?_, ?_,
    fun p hp => c.injective.mem_set_image.trans (h.mem_iff p hp)⟩
  · show c.prodCongr (Homeomorph.refl ℝ) (Ψ (c.symm x, t)) = _
    rw [h.early _ t ht]
    exact Prod.ext (c.apply_symm_apply x) rfl
  · show c.prodCongr (Homeomorph.refl ℝ) (Ψ (c.symm x, t)) = _
    rw [h.late _ t ht]
    rfl
  · show c.prodCongr (Homeomorph.refl ℝ) (Ψ (c.symm x, t)) = _
    rw [h.far _ (fun hK => hx ⟨_, hK, c.apply_symm_apply x⟩)]
    exact Prod.ext (c.apply_symm_apply x) rfl
  · rw [← stripTrace_image, ← h.image, image_image, image_image]
    refine image_congr fun w _ => ?_
    show c.prodCongr (Homeomorph.refl ℝ) (Ψ ((c.prodCongr (Homeomorph.refl ℝ)).symm _)) = _
    rw [Homeomorph.symm_apply_apply]

namespace Opening

variable (O : Opening) (h₀ : ℝ)

/-- The region in which the surface moves. -/
def region : Set ((ℝ × ℝ) × ℝ) := (Icc (-1) 1 ×ˢ Icc (-2) 2) ×ˢ Icc (h₀ - 1) (h₀ + 1)

theorem isCompact_region : IsCompact (region h₀) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

theorem flatten_of_notMem {x : (ℝ × ℝ) × ℝ} (hx : x ∉ region h₀) (t : ℝ) :
    O.flatten h₀ (x, t) = (x, t) := by
  refine O.flatten_far h₀ ?_
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_lt] at h1 h2 h3
  exact hx ⟨⟨⟨h1.1.le, h1.2.le⟩, h2.1.le, h2.2.le⟩, by linarith, by linarith⟩

/-- The strip begins on the first curve. -/
theorem strip_mem_surface_iff {p : ℝ × ℝ} : (O.strip h₀ p, 0) ∈ O.surface h₀ ↔ |p.1| = 1 :=
  (O.mem_surface_zero h₀).trans ((and_iff_right rfl).trans (O.abs_strip h₀ p).2)

/-- A surface whose curve runs through at first becomes flat. -/
theorem isFlattening {A : Set ((ℝ × ℝ) × ℝ)} {C : Set Place}
    (hout : ∀ w, w ∉ inside → (w ∈ C ↔ w.1 ∈ A)) (hin : ∀ w ∈ inside, w ∈ C ↔ w ∈ O.surface h₀)
    (hA : ∀ x, (x, 0) ∈ C ↔ x ∈ A) :
    IsFlattening C A (O.strip h₀) (O.flatten h₀) (O.top h₀) (region h₀) :=
  ⟨isCompact_region h₀, fun _ _ ht => O.flatten_early h₀ ht, fun x _ ht => O.flatten_top h₀ ht x,
    fun _ hx t => O.flatten_of_notMem h₀ hx t, O.flatten_image h₀ hout hin hA, fun p hp => by
      rw [← hA, hin _ (O.strip_mem_inside h₀ (mem_image_of_mem _ hp) 0), strip_mem_surface_iff]⟩

/-- The time reversed. -/
def reverseTime : Place ≃ₜ Place :=
  (Homeomorph.refl _).prodCongr (Homeomorph.subLeft 1)

/-- A surface whose curve is cut at first becomes flat: seen backwards in time it runs through. -/
theorem isFlattening_reverse {A J : Set ((ℝ × ℝ) × ℝ)} {C : Set Place}
    (hout : ∀ w, w ∉ inside → ((w.1, 1 - w.2) ∈ C ↔ w.1 ∈ A))
    (hin : ∀ w ∈ inside, (w.1, 1 - w.2) ∈ C ↔ w ∈ O.surface h₀)
    (hA : ∀ x, (x, 1) ∈ C ↔ x ∈ A) (hJ : ∀ x, (x, 0) ∈ C ↔ x ∈ J) :
    IsFlattening C J (fun p => (O.top h₀).symm (O.strip h₀ (p.2, p.1)))
      (reverseTime.trans ((O.flatten h₀).trans (reverseTime.trans
        ((O.top h₀).symm.prodCongr (Homeomorph.refl ℝ))))) (O.top h₀).symm (region h₀) := by
  set φ := O.top h₀ with hφ
  set Ψ : Place ≃ₜ Place := reverseTime.trans ((O.flatten h₀).trans (reverseTime.trans
    (φ.symm.prodCongr (Homeomorph.refl ℝ)))) with hΨ
  have hval : ∀ x t, Ψ (x, t) =
      (φ.symm (O.flatten h₀ (x, 1 - t)).1, 1 - (O.flatten h₀ (x, 1 - t)).2) := fun x t => rfl
  have h1 : ∀ x, ∀ t ≤ 0, Ψ (x, t) = (x, t) := fun x t ht => by
    rw [hval, O.flatten_top h₀ (by linarith), sub_sub_cancel, φ.symm_apply_apply]
  have h2 : O.flatten h₀ '' {w | (w.1, 1 - w.2) ∈ C} = stripTrace A (O.strip h₀) :=
    O.flatten_image h₀ hout hin fun x => by simp [hA]
  have h3 : Ψ '' C = stripTrace {x | φ x ∈ A \ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪
      O.strip h₀ '' Icc (-1) 1 ×ˢ {-1, 1}} (fun p => φ.symm (O.strip h₀ (p.2, p.1))) := by
    rw [← stripTrace_reverse φ fun p hp => ?_, ← h2]
    swap
    · have h4 := hin _ (O.strip_mem_inside h₀ (mem_image_of_mem _ hp) 0)
      rwa [sub_zero, hA, strip_mem_surface_iff] at h4
    ext w
    obtain ⟨⟨x, t⟩, rfl⟩ := Ψ.surjective w
    rw [Ψ.injective.mem_set_image, hval]
    simp only [mem_ofPred_eq, φ.apply_symm_apply, sub_sub_cancel, Prod.mk.eta,
      (O.flatten h₀).injective.mem_set_image]
  have h4 : {x | φ x ∈ A \ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪
      O.strip h₀ '' Icc (-1) 1 ×ˢ {-1, 1}} = J := by
    ext x
    rw [← hJ, ← Ψ.injective.mem_set_image, h1 x 0 le_rfl, h3, mem_stripTrace_zero]
  rw [h4] at h3
  refine ⟨isCompact_region h₀, h1, fun x t ht => ?_, fun x hx t => ?_, h3, fun p hp => ?_⟩
  · rw [hval, O.flatten_early h₀ (by simpa using ht), sub_sub_cancel]
  · have h5 : φ x = x := congrArg Prod.fst (O.flatten_of_notMem h₀ hx 1)
    rw [hval, O.flatten_of_notMem h₀ hx, sub_sub_cancel, φ.symm_apply_eq.2 h5.symm]
  · have h5 : (p.2, p.1) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hp.2, hp.1⟩
    rw [← h4, mem_ofPred_eq, φ.apply_symm_apply, mem_union, or_iff_right fun h => h.2
      (mem_image_of_mem _ h5), (O.strip_injective h₀).mem_set_image]
    simp only [mem_prod, hp.2, true_and, mem_insert_iff, mem_singleton_iff]
    rw [abs_eq zero_le_one, or_comm]

end Opening

end FurtherProofs.HaydenSundberg

end
