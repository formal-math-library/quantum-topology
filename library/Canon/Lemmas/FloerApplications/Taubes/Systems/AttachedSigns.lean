/-
The sign of systems on the cylinder that are attached to several ends of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearPieces
import Canon.Lemmas.FloerApplications.Taubes.Systems.Attach

/-!
# The sign of systems attached to several ends

Linear equations on the cylinder are attached to several ends of a punctured surface, far out. The
new equation, and those close to it, are uniquely solvable, and their sign is the product of the
signs of the parts and of the sign that comes from the order of the unknowns and equations.

## Main result

* `FarFloer.Taubes.AreSurfaceSigns.exists_attachAll`: the sign.
-/

universe u

open Complex EmbeddedContact Filter Function Manifold Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}

/-- Far out the ends at two punctures are disjoint. -/
theorem exists_re_endCoordinate_le [T2Space v.Domain] {p q : v.Domain} (hpq : p ≠ q) (s s' : ℤˣ) :
    ∃ a : ℝ, ∀ z ∈ (chartAt ℂ p).source, a ≤ s * (endCoordinate v p s z).re →
      z ∈ (chartAt ℂ q).source → s' * (endCoordinate v q s' z).re ≤ a := by
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  obtain ⟨a, ha⟩ := exists_forall_mem_source s (nhdsWithin_le_nhds (hU.mem_nhds hpU))
  obtain ⟨b, hb⟩ := exists_forall_mem_source s' (nhdsWithin_le_nhds (hV.mem_nhds hqV))
  refine ⟨max (a + 1) b, fun z hz h1 hz' => ?_⟩
  by_contra! h2
  exact disjoint_left.1 hUV (ha z hz (by linarith [le_max_left (a + 1) b]))
    (hb z hz' ((le_max_right _ _).trans_lt h2))

namespace SurfaceSystem

variable {S : SurfaceSystem v} {p : v.Domain} {ρ ε : ℝ}

theorem IsClose.mono (h : S.IsClose σ l p ρ ε) {ε' : ℝ} (hε : ε ≤ ε') : S.IsClose σ l p ρ ε' :=
  fun z hz hzp hR => ⟨fun q => ((h z hz hzp hR).1 q).trans
    (mul_le_mul_of_nonneg_right hε (norm_nonneg q)), (h z hz hzp hR).2⟩

/-- If a system is attached to one end, then the others do not change far out. -/
theorem eventually_isClose_attach [T2Space v.Domain] {ℓ : CylinderSystem} (h : ℓ.IsRegular)
    {q : v.Domain} (hpq : p ≠ q) : ∀ᶠ a : ℝ in atTop, ∀ (S : SurfaceSystem v) (ρ x ε : ℝ),
      S.IsClose σ l p ρ ε → a ≤ ρ → a + a ≤ x → (S.attach σ l q x ℓ).IsClose σ l p ρ ε := by
  obtain ⟨a, ha⟩ := exists_re_endCoordinate_le hpq (σ p) (σ q)
  obtain ⟨R, hR⟩ := h.exists_eq
  have h1 : ∀ᶠ b : ℝ in atTop, ∀ f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation,
      ∀ s t, b ≤ |s| → f (s, t) = 0 :=
    (eventually_all_finite ((finite_range _).union (finite_range _))).2 fun f hf => by
      obtain ⟨-, -, R', hR'⟩ := h.border f hf
      filter_upwards [eventually_ge_atTop R'] with b hb s t hs using hR' s t (hb.trans hs)
  filter_upwards [h1, eventually_ge_atTop a, eventually_ge_atTop R] with b hb hab hRb S ρ x ε hS
    hbρ hx z hz hzp hzρ
  obtain ⟨h2, h3, h4⟩ := hS z hz hzp hzρ
  -- the cylinder is far away
  have h5 (hz' : z ∈ (chartAt ℂ q).source) :
      b ≤ (-σ q : ℤˣ) * ((endCoordinate v q (σ q) z).re - (σ q : ℤ) * x) := by
    have h6 := ha z hz (hab.trans (hbρ.trans hzρ)) hz'
    obtain h7 | h7 := Int.units_eq_one_or (σ q) <;> simp only [h7] at h6 ⊢ <;> push_cast at h6 ⊢ <;>
      linarith
  have h6 (hz' : z ∈ (chartAt ℂ q).source) {f : ℝ × ℝ → ℂ}
      (hf : f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation) :
      f ((endCoordinate v q (σ q) z).re - (σ q : ℤ) * x, (endCoordinate v q (σ q) z).im) = 0 := by
    refine hb f hf _ _ ((h5 hz').trans ((le_abs_self _).trans_eq ?_))
    rw [abs_mul]
    obtain h7 | h7 := Int.units_eq_one_or (σ q) <;> simp [h7]
  have h7 : (S.attach σ l q x ℓ).term z = S.term z := by
    refine (add_eq_left).2 (indicator_apply_eq_zero.2 fun hz' => ?_)
    rw [hR _ _ _ (hRb.trans (h5 hz')), sub_self, smul_zero, ContinuousLinearMap.zero_comp]
  have h8 : (S.attach σ l q x ℓ).limit p = S.limit p := by
    classical exact update_of_ne hpq _ _
  refine ⟨fun w => by rw [h7, h8]; exact h2 w, Fin.addCases (fun i => ?_) fun i => ?_,
    Fin.addCases (fun i => ?_) fun i => ?_⟩
  · exact (congrFun (Fin.append_left _ _ i) z).trans (h3 i)
  · simp only [attach, ValueBorder.append, Fin.append_right]
    exact indicator_apply_eq_zero.2 fun hz' => by rw [h6 hz' (.inl ⟨i, rfl⟩), mul_zero]
  · exact (congrFun (Fin.append_left _ _ i) z).trans (h4 i)
  · simp only [attach, ValueBorder.append, Fin.append_right]
    exact indicator_apply_eq_zero.2 fun hz' => h6 hz' (.inr ⟨i, rfl⟩)

theorem border_m_attachAll (x : v.Domain → ℝ) (L : List (v.Domain × CylinderSystem)) :
    ∀ S : SurfaceSystem v,
      (S.attachAll σ l x L).border.m = S.border.m + (L.map fun q => q.2.border.m).sum := by
  induction L with
  | nil => exact fun S => rfl
  | cons q L h => exact fun S => (h _).trans (by
      rw [List.map_cons, List.sum_cons, ← add_assoc]
      rfl)

theorem border_n_attachAll (x : v.Domain → ℝ) (L : List (v.Domain × CylinderSystem)) :
    ∀ S : SurfaceSystem v,
      (S.attachAll σ l x L).border.n = S.border.n + (L.map fun q => q.2.border.n).sum := by
  induction L with
  | nil => exact fun S => rfl
  | cons q L h => exact fun S => (h _).trans (by
      rw [List.map_cons, List.sum_cons, ← add_assoc]
      rfl)

end SurfaceSystem

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y}
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {R : Type*} [LinearOrder R] {r : v.Domain → R}
  {ν : SurfaceSystem v → ℤ}

/-- The limits matter at the punctures only. -/
theorem SurfaceSystem.IsRegular.congr_limit {S : SurfaceSystem v} {κ : ℝ} (h : S.IsRegular hY κ)
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hA : ∀ p ∈ v.punctures, A p = S.limit p) :
    SurfaceSystem.IsRegular ⟨S.term, A, S.border⟩ hY κ where
  isBoundedTerm := h.isBoundedTerm
  norm_le := h.norm_le
  isSymmetricLoop p hp := by
    have h1 := h.isSymmetricLoop p hp
    rwa [← hA p hp] at h1
  isNondegeneratePotential p hp := by
    have h1 := h.isNondegeneratePotential p hp
    rwa [← hA p hp] at h1
  hasEndLoops p hp := by
    have h1 := h.hasEndLoops p hp
    rwa [← hA p hp] at h1
  even := h.even
  isInvertible := h.isInvertible
  pos := h.pos
  le_norm := h.le_norm

namespace AreSurfaceSigns

variable (h : AreSurfaceSigns σ₀ d hY r ν)

include h

/-- The sign does not depend on the limits off the punctures. -/
theorem congr_limit {S : SurfaceSystem v} {κ : ℝ} (hS : S.IsRegular hY κ)
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hA : ∀ p ∈ v.punctures, A p = S.limit p) :
    ν ⟨S.term, A, S.border⟩ = ν S := by
  have h1 := h.mul_eq_sign (hS.congr_limit hA) hS hA fun _ _ _ => rfl
  obtain ⟨h2, h3⟩ | ⟨h2, h3⟩ := Int.mul_eq_one_iff_eq_one_or_neg_one.1 (h1.trans (sign_self _))
  · rw [h2, h3]
  · rw [h2, h3]

/-- Systems attached to several ends, far out, are uniquely solvable, and their signs multiply. -/
theorem exists_isRegular_attachAll {L : List (v.Domain × CylinderSystem)}
    (hL : (L.map Prod.fst).Nodup) (hL' : ∀ q ∈ L, q.1 ∈ v.punctures ∧ q.2.IsRegular) :
    ∀ {κ : ℝ}, 0 < κ → ∃ ε > 0, ∃ κ' > 0, ∃ a : ℝ, ∀ (S : SurfaceSystem v) (ρ x : v.Domain → ℝ),
      S.IsRegular hY κ → (∀ q ∈ L, S.limit q.1 = q.2.limit (-σ q.1) ∧
        S.IsClose σ l q.1 (ρ q.1) ε ∧ a ≤ ρ q.1 ∧ ρ q.1 + a ≤ x q.1) →
          (S.attachAll σ l x L).IsRegular hY κ' ∧ ν (S.attachAll σ l x L) =
            attachSign σ r d S.limit S.border.n L *
              (ν S * (L.map fun q => q.2.signBy σ₀).prod) := by
  induction L with
  | nil => exact fun {κ} hκ => ⟨1, one_pos, κ, hκ, 0, fun S ρ x hS _ =>
      ⟨hS, ((one_mul _).trans (mul_one _)).symm⟩⟩
  | cons q L ih =>
    classical
    intro κ hκ
    rw [List.map_cons, List.nodup_cons] at hL
    obtain ⟨hq, hqr⟩ := hL' q List.mem_cons_self
    obtain ⟨ε₁, hε₁, κ₁, hκ₁, a₁, h1⟩ := h.attach hqr hκ
    obtain ⟨ε₂, hε₂, κ₂, hκ₂, a₂, h2⟩ := ih hL.2
      (fun q' hq' => hL' q' (List.mem_cons_of_mem q hq')) hκ₁
    have hne {q' : v.Domain × CylinderSystem} (hq' : q' ∈ L) : q'.1 ≠ q.1 := fun h0 =>
      hL.1 (h0 ▸ List.mem_map_of_mem hq')
    obtain ⟨a, h3, h4, h5⟩ := (((eventually_all_finite L.finite_toSet).2 fun q' hq' =>
      SurfaceSystem.eventually_isClose_attach (σ := σ) (l := l) hqr (hne hq')).and
        ((eventually_ge_atTop a₁).and (eventually_ge_atTop a₂))).exists
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, κ₂, hκ₂, a, fun S ρ x hS hx => ?_⟩
    obtain ⟨h6, h7, hρ, h8⟩ := hx q List.mem_cons_self
    obtain ⟨h9, h10⟩ := h1 S q.1 (ρ q.1) (x q.1) hS hq h6 (h7.mono (min_le_left _ _)) (h4.trans hρ)
      (by linarith)
    obtain ⟨h11, h12⟩ := h2 (S.attach σ l q.1 (x q.1) q.2) ρ x h9 fun q' hq' => by
      obtain ⟨h13, h14, h15, h16⟩ := hx q' (List.mem_cons_of_mem q hq')
      exact ⟨(update_of_ne (hne hq') _ _).trans h13, h3 q' hq' S (ρ q'.1) (x q.1) ε₂
        (h14.mono (min_le_right _ _)) h15 (by linarith), h5.trans h15, by linarith⟩
    have h13 : attachSign σ r d S.limit S.border.n (q :: L) = _ * attachSign σ r d
      (S.attach σ l q.1 (x q.1) q.2).limit (S.attach σ l q.1 (x q.1) q.2).border.n L := rfl
    refine ⟨h11, h12.trans ?_⟩
    rw [h10, h13, List.map_cons, List.prod_cons]
    ring

/-- **The sign of systems attached to several ends.** -/
theorem exists_attachAll {L : List (v.Domain × CylinderSystem)}
    (hL : (L.map Prod.fst).Nodup) (hL' : ∀ q ∈ L, q.1 ∈ v.punctures ∧ q.2.IsRegular) (m n : ℕ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∃ κ' > 0, ∃ a : ℝ, ∀ (S S' : SurfaceSystem v) (ρ x : v.Domain → ℝ),
      S.IsRegular hY κ → S.border.m = m → S.border.n = n →
      (∀ q ∈ L, S.limit q.1 = q.2.limit (-σ q.1) ∧ S.IsClose σ l q.1 (ρ q.1) ε ∧ a ≤ ρ q.1 ∧
        ρ q.1 + a ≤ x q.1) → (S.attachAll σ l x L).IsNear hY ε S' → S'.IsRegular hY κ' ∧
        ν S' = attachSign σ r d S.limit n L * (ν S * (L.map fun q => q.2.signBy σ₀).prod) := by
  obtain ⟨ε₁, hε₁, κ₁, hκ₁, a, h1⟩ := h.exists_isRegular_attachAll hL hL' hκ
  obtain ⟨ε₂, hε₂, h2⟩ := h.eq_of_norm_sub_le (m + (L.map fun q => q.2.border.m).sum)
    (n + (L.map fun q => q.2.border.n).sum) hκ₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, κ₁ / 2, half_pos hκ₁, a, ?_⟩
  rintro S S' ρ x hS rfl rfl hx hS'
  obtain ⟨h3, h4⟩ := h1 S ρ x hS fun q hq => (hx q hq).imp_right fun h =>
    h.imp_left fun h => h.mono (min_le_left _ _)
  rw [← h4]
  rw [← SurfaceSystem.border_m_attachAll (σ := σ) (l := l) x L S,
    ← SurfaceSystem.border_n_attachAll (σ := σ) (l := l) x L S] at h2
  generalize S.attachAll σ l x L = T at h2 h3 hS'
  obtain ⟨B, A, m, n, f, g⟩ := T
  obtain ⟨B', A', m', n', f', g'⟩ := S'
  obtain ⟨h5, h6, h7, h8, h9, h10⟩ := hS'
  have h11 : ∃ (hm : m = m') (hn : n = n'), _ := h10
  obtain ⟨rfl, rfl, h10, h11⟩ := h11
  obtain ⟨h12, h13⟩ := h2 A B B' f f' g g' h3 h5 (fun z hz P => h6 z P hz) (fun p hp => by
    rw [← show A' p = A p from h8 p hp]
    exact h7 p hp) (fun z hz => (h9 z hz).trans (min_le_right _ _))
    (fun i => (h10 i).trans (min_le_right _ _)) fun i => (h11 i).trans (min_le_right _ _)
  exact ⟨h12.congr_limit h8, (h.congr_limit h12 h8).trans h13⟩

end AreSurfaceSigns

end FarFloer.Taubes
