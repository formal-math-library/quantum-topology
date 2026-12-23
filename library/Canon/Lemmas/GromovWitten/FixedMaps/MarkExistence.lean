/-
A differential with poles at marked points that has given restrictions to the parts of a map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MarkParts

/-!
# Differentials with poles at marked points and given restrictions

A fixed stable map is put together from the curves at the vertices of a graph and from covers of a
line.  Differentials on the curves, with simple poles at the points where they meet covers or discs,
and multiples of `dz / z` on the covers are the restrictions of one differential if their residues
at the nodes are opposite.

## Main result

* `GromovWitten.FixedMaps.AssembledMap.exists_markForm`
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- **The differential `dz / z` on a cover** with values in a line bundle of positive degree has no
pole over `∞`. -/
theorem exists_hasLinePoles_inv {d : ℕ} (hd : d ≠ 0) {l : ℤ} (hl : 0 < l) {S : Set (OnePoint ℂ)}
    (hS : S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) (h0 : ((0 : ℂ) : OnePoint ℂ) ∈ S) :
    ∃ σ α, HasLinePoles (OnePoint.map fun z : ℂ => z ^ d) l σ S α ∧
      (∀ z ≠ 0, σ false ⟨chartZero, chartZero_mem_atlas⟩ z = z⁻¹) ∧
      α false ((0 : ℂ) : OnePoint ℂ) = 1 ∧ α true ∞ = 0 := by
  obtain ⟨η, a, hη, ha0, -, hz⟩ := exists_hasPoles_inv
  have hpos : 0 < l * d := mul_pos hl (by exact_mod_cast hd.bot_lt)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (L : ℤ) = l * d := ⟨_, Int.toNat_of_nonneg hpos.le⟩
  have hL0 : L ≠ 0 := fun h => hpos.ne' (by rw [← hL, h, Nat.cast_zero])
  have h1 : monomialSection 0 L true ∞ = 0 := by
    rw [monomialSection_apply _ _ (by simp [framePole]), if_pos rfl, chartInfty_apply,
      sphereInv_infty, chartZero_coe]
    exact zero_pow hL0
  have h2 (x : OnePoint ℂ) (hx : x ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))) :
      (OnePoint.map fun z : ℂ => z ^ d) x = ((0 : ℂ) : OnePoint ℂ) ∨
        (OnePoint.map fun z : ℂ => z ^ d) x = ∞ :=
    hx.imp (map_pow_eq_framePole_iff (b := true) hd).2 (map_pow_eq_framePole_iff (b := false) hd).2
  obtain ⟨σ, hσ, hv⟩ := exists_hasLinePoles_mul (mdifferentiable_map_pow hd).continuous (toFinite _)
    hS h2 (monomialSection_mem hd (k := 0) (m := L) (by rw [Nat.cast_zero, zero_add, hL])) hη
    fun b x hx hb => by
      obtain rfl | rfl := hx.1
      · exact absurd h0 hx.2
      · cases b
        · exact absurd ((map_pow_eq_framePole_iff (b := false) hd).2 rfl) hb
        · rw [h1, zero_mul]
  refine ⟨σ, _, hσ, fun z hz0 => ?_, ?_, ?_⟩
  · rw [hv false ⟨chartZero, chartZero_mem_atlas⟩ z (chartZero_target ▸ trivial) (not_or.2
      ⟨fun h => hz0 (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩) (OnePoint.coe_ne_infty _),
      hz z hz0]
    exact (congrArg (· * z⁻¹) ((monomialSection_coe 0 L z).trans (pow_zero z))).trans (one_mul _)
  · rw [ha0, monomialSection_coe, pow_zero, one_mul]
  · rw [h1, zero_mul]

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b} {l : ℤ}

/-- At most one cover ends at a point to which a disc is joined. -/
theorem eq_of_isPoint_leg {j : Fin h} {s t : Fin e × Bool}
    (hs : slotVertex Γ m (.inl s) = .inl (Γ.leg j)) (ht : slotVertex Γ m (.inl t) = .inl (Γ.leg j))
    (hp : IsPoint Γ m (.inl (Γ.leg j))) : s = t := by
  by_contra hst
  have h1 : slotVertex Γ m (.inr (j.castAdd n)) = .inl (Γ.leg j) := by simp [slotVertex]
  have h2 : [Sum.inr (j.castAdd n), Sum.inl s, Sum.inl t] ⊆ slots Γ m (.inl (Γ.leg j)) := by
    simp [mem_slots, h1, hs, ht]
  have h3 := ((List.nodup_cons.2 ⟨by simp, by simpa using hst⟩ :
    [Sum.inr (j.castAdd n), Sum.inl s, Sum.inl t].Nodup).subperm h2).length_le
  have h4 : (slots Γ m (.inl (Γ.leg j))).length ≤ 2 := le_of_add_le_right hp
  exact absurd (h3.trans h4) (by simp)

/-- **A differential with given restrictions**: on the covers it is a multiple of `dz / z`. -/
theorem AssembledMap.exists_markForm (A : AssembledMap Γ m)
    (η : ∀ v : {v // ¬ IsPoint Γ m v},
      poleForms (A.part v).node ((A.part v).mark '' poleMarks Γ m v))
    (c : Fin e → ℂ) (hl : c = 0 ∨ 0 < l)
    (h1 : ∀ (v : {v // ¬ IsPoint Γ m v}) (y : Fin (numPoints Γ m v)) (s : Fin e × Bool),
      (slots Γ m v)[(y : ℕ)]? = some (.inl s) →
        HasSimpleResidue (η v).1 ((A.part v).mark y) (if s.2 then 0 else -c s.1))
    (h2 : ∀ k, c k ≠ 0 → IsPoint Γ m (.inl (Γ.ends k).1) → (Γ.ends k).1 ∈ range Γ.leg) :
    ∃ θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map),
      (∀ v : {v // ¬ IsPoint Γ m v}, pullForm (A.curve v) (θ.1 v.1.isRight) = (η v).1) ∧
      ∀ k, ∀ z ≠ 0, pullForm (A.cover k) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z =
        c k / z := by
  have hA := A.isAssembly
  set S := branches A.map.curve.node ∪ discMarks A.map
  have hS : S.Finite := ((finite_range _).union (finite_range _)).union (finite_range _)
  choose β hβ using fun v => exists_residues_of_mem_poleForms (η v).2
  have hσ : ∀ k, ∃ σ α, HasLinePoles (A.map.toFun ∘ A.cover k) l σ (A.cover k ⁻¹' S) α ∧
      (∀ z ≠ 0, σ false ⟨chartZero, chartZero_mem_atlas⟩ z = c k / z) ∧
      ∀ s, α s (endPoint s) = if s then 0 else c k := fun k => by
    by_cases hk : c k = 0
    · refine ⟨0, 0, ?_, fun z _ => ?_, fun s => ?_⟩
      · simpa using HasLinePoles.sum (φ := A.map.toFun ∘ A.cover k) (l := l)
          (S := A.cover k ⁻¹' S) (s := (∅ : Finset Unit)) (θ := 0) (a := 0) (by simp)
      · rw [hk, zero_div]; rfl
      · simp [hk]
    · have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ A.cover k ⁻¹' S := by
        by_cases hp : IsPoint Γ m (.inl (Γ.ends k).1)
        · obtain ⟨j, hj⟩ := h2 k hk hp
          refine .inr ⟨j, hA.mark_cover _ (k, false) ?_ hp⟩
          simp [slotVertex, hj]
        · exact .inl ((hA.mem_branches_cover (s := (k, false))).2 (.inl hp))
      have h3 : A.cover k ⁻¹' S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞} := by
        rintro z (hz | hz)
        · obtain ⟨s, rfl⟩ := hA.exists_eq_endPoint hz
          cases s
          exacts [.inl rfl, .inr rfl]
        · exact .inl (A.eq_zero_of_cover_mem_discMarks hz)
      obtain ⟨σ, α, h4, h5, h6, h7⟩ := exists_hasLinePoles_inv (Γ.degree_pos k).ne'
        (hl.resolve_left fun h => hk (congrFun h k)) h3 h0
      rw [← show A.map.toFun ∘ A.cover k = _ from funext (hA.cover k).2.2] at h4
      refine ⟨c k • σ, c k • α, h4.smul _, fun z hz => ?_, fun s => ?_⟩
      · exact congrArg (c k * ·) (h5 z hz)
      · cases s
        · exact (congrArg (c k * ·) h6).trans (mul_one _)
        · exact (congrArg (c k * ·) h7).trans (mul_zero _)
  choose σ α hσ hσz hα using hσ
  obtain ⟨θ, ρ, hθ, hθv, hθk, hρv, hρk⟩ := hA.exists_hasLinePoles hS.isClosed
    (τ := fun v b => if b = v.1.isRight then (η v).1 else 0) (β := fun v _ => β v)
    (fun v => (A.preimage_curve_poles v.2).symm ▸
      hasLinePoles_of_mem_poleForms (hA.curve v v.2).2.2 (η v).2 (hβ v) l) hσ
  have hres : ∀ b, ∀ w ∈ A.map.curve.nodePairs, ∃ x y, w = s(x, y) ∧
      (A.map.toFun x ≠ framePole b → ρ b x + ρ b y = 0) := fun b w hw => by
    obtain ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩ | ⟨v, x, s, hv, hs, rfl⟩ | ⟨s, t, hst, hvt, hs, rfl⟩ :=
      (hA.mem_nodePairs w).1 hw
    · refine ⟨_, _, rfl, fun _ => ?_⟩
      obtain ⟨r, h3, h4⟩ := (η ⟨v, hv⟩).2.2.1 k
      rw [hρv ⟨v, hv⟩, hρv ⟨v, hv⟩, (hβ ⟨v, hv⟩ _ (.inl (.inl ⟨k, rfl⟩))).unique h3,
        (hβ ⟨v, hv⟩ _ (.inl (.inr ⟨k, rfl⟩))).unique h4, add_neg_cancel]
    · refine ⟨_, _, rfl, fun hb => ?_⟩
      obtain rfl := hA.eq_of_toFun_endPoint_ne (s := s) (by
        rwa [hA.toFun_endPoint, ← isRight_slotVertex (Γ := Γ) (m := m) s, slotVertex_of_getElem? hs,
          ← (hA.curve v hv).2.2 ((A.part v).mark x)])
      rw [hρv ⟨v, hv⟩, hρk, hα, (hβ ⟨v, hv⟩ _ (.inr ⟨x, mem_poleMarks.2
        (.inl (mem_endMarks.2 ⟨s, hs⟩)), rfl⟩)).unique (h1 ⟨v, hv⟩ x s hs)]
      cases s.2 <;> simp
    · refine ⟨_, _, rfl, fun hb => ?_⟩
      have h3 {s t : Fin e × Bool} (hst : s ≠ t) (hvt : slotVertex Γ m (.inl s) =
          slotVertex Γ m (.inl t)) (hs : IsPoint Γ m (slotVertex Γ m (.inl s))) :
          α s.1 s.2 (endPoint s.2) = 0 := by
        obtain ⟨k, _ | _⟩ := s
        · refine (hα k false).trans (by_contra fun hk => ?_)
          obtain ⟨j, hj⟩ := h2 k hk hs
          have h4 : slotVertex Γ m (.inl (k, false)) = .inl (Γ.leg j) := by simp [slotVertex, hj]
          exact hst (eq_of_isPoint_leg h4 (hvt ▸ h4) (h4 ▸ hs))
        · exact hα k true
      have hst' : s.2 = t.2 := by
        rw [← isRight_slotVertex (Γ := Γ) (m := m) s, ← isRight_slotVertex (Γ := Γ) (m := m) t, hvt]
      obtain rfl := hA.eq_of_toFun_endPoint_ne hb
      rw [hρk, hρk, h3 hst hvt hs, hst', h3 hst.symm hvt.symm (hvt ▸ hs), add_zero]
  refine ⟨⟨θ, hθ.isForm, hθ.eq_zpow_mul, fun b k hk => ⟨ρ b (A.map.curve.node k).1,
    hθ.hasSimpleResidue b _ (.inl (.inl ⟨k, rfl⟩)) hk, ?_⟩, fun b x hx hb =>
      ⟨_, hθ.hasSimpleResidue b x (.inr hx) hb⟩⟩, fun v => (hθv v _).trans (if_pos rfl),
        fun k z hz => (congrFun (congrFun (hθk k false) _) z).trans (hσz k z hz)⟩
  have h3 : HasSimpleResidue (θ b) (A.map.curve.node k).2 (ρ b (A.map.curve.node k).2) :=
    hθ.hasSimpleResidue b _ (.inl (.inr ⟨k, rfl⟩)) (A.map.toFun_node k ▸ hk)
  obtain ⟨x, y, hxy, h⟩ := hres b _ ⟨k, rfl⟩
  obtain ⟨h4, h5⟩ | ⟨h4, h5⟩ := Sym2.eq_iff.1 hxy
  · rw [h4] at hk ⊢
    rwa [← eq_neg_of_add_eq_zero_right (h hk), ← h5]
  · rw [A.map.toFun_node, h5] at hk
    rwa [h4, ← eq_neg_of_add_eq_zero_left (h hk), ← h5]

end GromovWitten.FixedMaps
