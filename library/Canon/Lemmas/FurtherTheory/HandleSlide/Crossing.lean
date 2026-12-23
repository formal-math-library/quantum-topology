/-
Crossing identity cobordisms and mapping cylinders.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.ExchangeClass

/-!
# The braiding of relative cobordisms by mapping cylinders

A slide of the handles straightens the cobordism which the moving handles sweep out.  So the
braiding of two surfaces is the mapping cylinder of an exchange of their handles.

## Main results

* `FurtherTheory.isCobordismBraiding_iff`: braidings are exchanges of handles.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

open RelativeCobordismCat

variable {n : ℕ}

/-- The vector by which a foot moves. -/
theorem footShift_add_left (i : Fin n) (v : ℝ × ℝ) (q : Space) :
    ((q - handleVector n v) 0, (q - handleVector n v) 1) + footShift i ((i : ℕ) + v.1, v.2) =
      (q 0, q 1) := by
  simp [footShift, handleVector]

theorem sub_handleVector {f : ℝ × ℝ → ℝ × ℝ} {q : Space} {i : Fin n} {v : ℝ × ℝ}
    (h : f (q 0, q 1) = (q 0, q 1) + footShift i ((i : ℕ) + v.1, v.2)) :
    onSurface f q - handleVector n v = q := by
  ext j
  fin_cases j <;> simp [onSurface, handleVector, h, footShift]

/-- A map which moves the handles by `d` carries `F_n` to the surface with moved handles. -/
theorem MovesHandles.onSurface_mem_iff {d : Fin n → ℝ × ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    (hf : MovesHandles (fun i => ((i : ℕ) + (d i).1, (d i).2)) f) {q : Space} :
    onSurface f q ∈ movedSurface d ↔ q ∈ standardSurface n := by
  have hsq : ∀ p, ‖f p‖ ≤ 1 ↔ ‖p‖ ≤ 1 := fun p => by
    refine not_iff_not.1 (not_le.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ not_le.symm))
    · rwa [hf.1.1 (hf.2.1 _ h.le)] at h
    · rwa [hf.2.1 _ h.le]
  have hback : ∀ i, coreDistSq n i (onSurface f q - handleVector n (d i)) ≤ (1 / 12) ^ 2 →
      onSurface f q - handleVector n (d i) = q := fun i h => by
    have h1 := hf.2.2 i _ (mem_footRegion h)
    rw [footShift_add_left] at h1
    have h2 := hf.1.1 h1
    ext j
    fin_cases j
    exacts [congrArg Prod.fst h2, congrArg Prod.snd h2, by simp [onSurface, handleVector]]
  have hforth : ∀ i, coreDistSq n i q ≤ (1 / 12) ^ 2 →
      onSurface f q - handleVector n (d i) = q := fun i h =>
    sub_handleVector (hf.2.2 i _ (mem_footRegion h))
  have h1 : ∀ i, coreDistSq n i (onSurface f q - handleVector n (d i)) = (1 / 12) ^ 2 ↔
      coreDistSq n i q = (1 / 12) ^ 2 := fun i =>
    ⟨fun h => hback i h.le ▸ h, fun h => (congrArg _ (hforth i h.le)).trans h⟩
  have h2 : ∀ i, (1 / 12) ^ 2 ≤ coreDistSq n i (onSurface f q - handleVector n (d i)) ↔
      (1 / 12) ^ 2 ≤ coreDistSq n i q := fun i => by
    refine not_iff_not.1 (not_le.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ not_le.symm))
    · exact hback i h.le ▸ h
    · exact (congrArg _ (hforth i h.le)).trans_lt h
  have h3 : |onSurface f q 0| ≤ 1 ∧ |onSurface f q 1| ≤ 1 ↔ |q 0| ≤ 1 ∧ |q 1| ≤ 1 :=
    max_le_iff.symm.trans ((hsq (q 0, q 1)).trans max_le_iff)
  simp only [movedSurface, standardSurface, mem_ofPred_eq, h1, h2, ← and_assoc, h3]
  rfl

/-- The space swept out by the handles of `F_n` on their way along the paths `d`. -/
def sweptSet (d : Fin n → I → ℝ × ℝ) : Set (Space × ℝ) :=
  {p | ∃ τ : I, p.2 = 2 * τ - 1 ∧ p.1 ∈ movedSurface fun i => d i τ}

variable {d : Fin n → I → ℝ × ℝ} {φ : standardSurface n ≃ₜ standardSurface n}

/-- An isotopy which moves the handles straightens what they sweep out. -/
theorem exists_homeomorph_sweep (hφ : SlidesHandles d φ) :
    ∃ E : standardSurface n × Icc (-1 : ℝ) 1 ≃ₜ sweptSet d,
      (∀ x, (E (x, ⟨-1, by norm_num⟩) : Space × ℝ) = (x.1, -1)) ∧
      (∀ x, (E (x, ⟨1, by norm_num⟩) : Space × ℝ) = ((φ x).1, 1)) ∧
      ∀ (x : standardSurface n) (z : Icc (-1 : ℝ) 1), max |x.1 0| |x.1 1| = 1 →
        (E (x, z) : Space × ℝ) = (x.1, z.1) := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := slidesHandles_iff.1 hφ
  let u := iccHomeoI (-1 : ℝ) 1 (by norm_num)
  have hu : ∀ z : Icc (-1 : ℝ) 1, (z : ℝ) = 2 * u z - 1 := fun z => by
    rw [iccHomeoI_apply_coe]
    ring
  have hu' : ∀ (z : Icc (-1 : ℝ) 1) (τ : I), (z : ℝ) = 2 * τ - 1 → u z = τ := fun z τ h =>
    Subtype.ext (by linarith [hu z])
  let T : standardSurface n × Icc (-1 : ℝ) 1 → sweptSet d := fun z =>
    ⟨(onSurface (fun p => Φ (u z.2, p)) z.1, z.2), u z.2, hu z.2,
      (hΦ (u z.2)).onSurface_mem_iff.2 z.1.2⟩
  have hT : Continuous T := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    unfold onSurface
    fun_prop
  have hE : ∀ (x : standardSurface n) (z : Icc (-1 : ℝ) 1) (τ : I), (z : ℝ) = 2 * τ - 1 →
      (T (x, z) : Space × ℝ) = (onSurface (fun p => Φ (τ, p)) x, z.1) := fun x z τ h => by
    rw [← hu' z τ h]
  have hb : Bijective T := by
    refine ⟨fun ⟨x, z⟩ ⟨y, z'⟩ e => ?_, fun ⟨⟨q, z⟩, τ, hz, hq⟩ => ?_⟩
    · obtain ⟨e, ez⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
      obtain rfl : z = z' := Subtype.ext ez
      have h := (hΦ (u z)).1.1 (Prod.ext (congrArg (fun q : Space => q 0) e)
        (congrArg (fun q : Space => q 1) e))
      have h2 : x.1 2 = y.1 2 := (congrArg (fun q : Space => q 2) e :)
      refine Prod.ext (Subtype.ext ?_) rfl
      ext j
      fin_cases j
      exacts [congrArg Prod.fst h, congrArg Prod.snd h, h2]
    · obtain rfl : z = 2 * τ - 1 := hz
      obtain ⟨p, hp⟩ := (hΦ τ).1.2 (q 0, q 1)
      have h : onSurface (fun p => Φ (τ, p)) !₂[p.1, p.2, q 2] = q := by
        ext j
        fin_cases j
        exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, rfl]
      let z : Icc (-1 : ℝ) 1 := ⟨2 * τ - 1, by linarith [τ.2.1], by linarith [τ.2.2]⟩
      exact ⟨(⟨_, (hΦ τ).onSurface_mem_iff.1 (h.symm ▸ hq)⟩, z),
        Subtype.ext ((hE _ z τ rfl).trans (congrArg (·, z.1) h))⟩
  refine ⟨hT.homeoOfEquivCompactToT2 (f := Equiv.ofBijective T hb), fun x => ?_, fun x => ?_,
    fun x z hx => ?_⟩
  · exact (hE x _ 0 (by simp)).trans (congrArg (·, -1) (onSurface_eq_self (h0 _)))
  · exact (hE x _ 1 (by norm_num)).trans (congrArg (·, 1) (h1 x).symm)
  · exact (hE x z _ (hu z)).trans (congrArg (·, z.1) (onSurface_eq_self ((hΦ (u z)).2.1 _ hx.ge)))

/-- The handles sweep out a cobordism. -/
theorem exists_sweep {m : ℕ} (e : n = m) (hφ : SlidesHandles d φ) :
    ∃ (N : Cobordism m n) (H : N.carrier ≃ₜ sweptSet d),
      (∀ x, (H (N.bottom x) : Space × ℝ) = (x.1, -1)) ∧
      (∀ x, (H (N.top x) : Space × ℝ) = (x.1, 1)) ∧
      ∀ p, (H (N.side p) : Space × ℝ) = (!₂[p.1 0, p.1 1, 0], p.1 2) := by
  subst e
  obtain ⟨E, hb, ht, hs⟩ := exists_homeomorph_sweep hφ
  have hr := (slidesHandles_iff.1 hφ).fixesRim.symm
  refine ⟨Cobordism.mappingCylinder φ.symm hr, E, fun x => ?_, fun x => ?_, fun p => ?_⟩
  · rw [Cobordism.mappingCylinder_bottom hr x]
    exact hb x
  · rw [Cobordism.mappingCylinder_top hr x]
    exact (ht _).trans (by rw [φ.apply_symm_apply])
  · rw [Cobordism.mappingCylinder_side hr p]
    refine (hs _ _ (Cobordism.max_abs_rimPoint p)).trans (congrArg (·, p.1 2) ?_)
    ext j
    fin_cases j <;> simp [Cobordism.rimPoint, vertical]

/-- The mapping cylinder of a slide of the handles is what the handles sweep out. -/
theorem mk_sweep {m : ℕ} (e : n = m) (hφ : SlidesHandles d φ) (hr : FixesRim φ) {N : Cobordism m n}
    (H : N.carrier ≃ₜ sweptSet d) (hb : ∀ x, (H (N.bottom x) : Space × ℝ) = (x.1, -1))
    (ht : ∀ x, (H (N.top x) : Space × ℝ) = (x.1, 1))
    (hs : ∀ p, (H (N.side p) : Space × ℝ) = (!₂[p.1 0, p.1 1, 0], p.1 2)) :
    (CobordismClass.mk (Cobordism.mappingCylinder φ.symm hr.symm) : of n ⟶ of n) ≫
      eqToHom (congrArg of e) = (CobordismClass.mk N : of n ⟶ of m) := by
  subst e
  refine (Category.comp_id (X := of n) (Y := of n) _).trans (Quot.sound ?_)
  obtain ⟨E, eb, et, es⟩ := exists_homeomorph_sweep hφ
  refine Cobordism.equivalent_of_homeomorph (M := Cobordism.mappingCylinder φ.symm hr.symm) (N := N)
    (E.trans H.symm) fun p => H.symm_apply_eq.2 (Subtype.ext ?_)
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
  · refine ((congrArg (fun z => (E z : Space × ℝ)) (Cobordism.mappingCylinder_top hr.symm x)).trans
      (et _)).trans (Eq.trans ?_ (ht x).symm)
    rw [φ.apply_symm_apply]
  · refine ((congrArg (fun z => (E z : Space × ℝ)) (Cobordism.mappingCylinder_side hr.symm q)).trans
      (es _ _ (Cobordism.max_abs_rimPoint q))).trans ((congrArg (·, q.1 2) ?_).trans (hs q).symm)
    ext j
    fin_cases j <;> simp [Cobordism.rimPoint, vertical]
  · exact ((congrArg (fun z => (E z : Space × ℝ))
      (Cobordism.mappingCylinder_bottom hr.symm x)).trans (eb x)).trans (hb x).symm

variable {s t : ℕ}

/-- The paths of the exchange of two blocks that fill the row. -/
theorem slidesHandles_exchangePath_iff {φ : standardSurface (s + t) ≃ₜ standardSurface (s + t)} :
    SlidesHandles (exchangePath s t) φ ↔ SlidesAlong (exchangePlaces (s + t) 0 s t) φ := by
  refine slidesHandles_iff.trans (Eq.to_iff (congrArg (SlidesAlong · φ) ?_))
  funext τ i
  have hi : (i : ℕ) < 0 + s + t := i.isLt.trans_le (by omega)
  unfold exchangePlaces exchangeAt exchangePath
  by_cases h : (i : ℕ) < s
  · rw [if_pos h, if_pos ⟨Nat.zero_le _, by omega⟩]
    exact Prod.ext rfl (by ring)
  · rw [if_neg h, if_neg (by omega), if_pos ⟨by omega, hi⟩]
    exact Prod.ext (sub_eq_add_neg _ _).symm rfl

variable {c : of s ⊗ of t ⟶ of t ⊗ of s}

/-- **The braiding of two surfaces is the exchange of their handles.** -/
theorem isCobordismBraiding_iff : IsCobordismBraiding s t c ↔ IsHandleExchange (of s) (of t) c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨N, H, hb, ht, hs, rfl⟩
    obtain ⟨c, φ, hφ, hc⟩ := exists_isExchange (n := s + t) (a := 0) (s := s) (t := t) (by omega)
    exact ⟨c, ⟨φ, hφ, hc⟩, hc ▸ mk_sweep (Nat.add_comm s t) (slidesHandles_exchangePath_iff.2 hφ)
      hφ.fixesRim H hb ht hs⟩
  · rintro ⟨d, ⟨φ, hφ, rfl⟩, rfl⟩
    have h := slidesHandles_exchangePath_iff.2 hφ
    obtain ⟨N, H, hb, ht, hs⟩ := exists_sweep (Nat.add_comm s t) h
    exact ⟨N, H, hb, ht, hs, (mk_sweep (Nat.add_comm s t) h hφ.fixesRim H hb ht hs).symm⟩

end FurtherTheory

end
