/-
Lemmas only: squares of the first level handed to the second keep a chain sampled.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CutMove

/-!
# Retagging at the curve

Squares of level `0` may be given level `1` and the opposite sign, the squares themselves staying
in place.  The curve then loses their boundary.  If no third square is at their edges and each of
them comes to lie on the new curve, the chain stays sampled as soon as the vertices off the new
curve and those on it see the signs required round the retagged squares and exactness holds
(`FloerLinks.Detection.IsSampledChain.retag`).  A corner of the curve moved across its square
is the case of one square.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace SameSector)

variable {ι : Type*} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ} {T : Finset ι}

section

variable [DecidableEq ι]

/-- The signs after retagging. -/
def retagSign (T : Finset ι) (τ : ι → ℤˣ) (t : ι) : ℤˣ := if t ∈ T then -τ t else τ t

/-- The levels after retagging. -/
def retagLevel (T : Finset ι) (lev : ι → ℕ) (t : ι) : ℕ := if t ∈ T then 1 else lev t

/-- Retagged squares have the opposite boundary. -/
theorem edgeSign_retag (t : ι) (u v : Vertex) :
    edgeSign sq (retagSign T τ) t u v =
      if t ∈ T then -edgeSign sq τ t u v else edgeSign sq τ t u v := by
  by_cases ht : t ∈ T <;> simp [edgeSign, retagSign, ht]

end

/-- The sign that a sector sees depends on the squares at the vertex only. -/
theorem seesOneSign_congr {τ' : ι → ℤˣ} {v : Vertex}
    (h : ∀ t, v ∈ squareVertices (sq t) → τ' t = τ t) (o : Lattice.Octant) :
    SeesOneSign sq τ' v o ↔ SeesOneSign sq τ v o := by
  have key : ∀ t o' p, sq t = octantFace v o' p → τ' t = τ t := fun t o' p e =>
    h t (e ▸ squareVertices_octantFace v o' p)
  constructor <;> rintro ⟨b, hb⟩ <;> refine ⟨b, fun o' p t hs e => ?_⟩
  · have := hb o' p t hs e
    rwa [key t o' p e] at this
  · rw [key t o' p e]
    exact hb o' p t hs e

/-- A square that is the sole free one at a vertex stays so. -/
theorem IsSoleFreeAt.congr {τ' : ι → ℤˣ} {v : Vertex} {t : ι}
    (hf : IsSoleFreeAt sq τ t v) (h : ∀ t, v ∈ squareVertices (sq t) → τ' t = τ t) :
    IsSoleFreeAt sq τ' t v := by
  obtain ⟨o, p, e, h₁, h₂, h₃⟩ := hf
  exact ⟨o, p, e, (seesOneSign_congr h o).2 h₁, (seesOneSign_congr h _).2 h₂,
    fun o' ho' => h₃ o' ((seesOneSign_congr h o').1 ho')⟩

variable [Fintype ι] [DecidableEq ι] {lo hi : Vertex} {S S' : Finset Vertex}
  {next next' : Equiv.Perm Vertex}

/-- **Retagged chains stay sampled.**  Squares of level `0` without a third square at their edges
change to level `1` and the opposite sign, the curve loses their boundary and passes each of
them; round their vertices the signs are given, and exactness is given. -/
theorem IsSampledChain.retag (h : IsSampledChain lo hi S next sq τ lev)
    (hT : ∀ t ∈ T, lev t = 0)
    (hno : ∀ t ∈ T, ∀ u v, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∀ a b, edgeSign sq τ a u v ≠ 0 → edgeSign sq τ b u v ≠ 0 → a ≠ t → b ≠ t → a = b)
    (hcurve : IsCurve S' next')
    (hchain : ∀ u v, curveChain S' next' u v =
      curveChain S next u v - ∑ t ∈ T, edgeSign sq τ t u v)
    (hroot : ∀ t ∈ T, ∃ u v, curveChain S' next' u v ≠ 0 ∧ edgeSign sq τ t u v ≠ 0)
    (hfree : ∀ t ∈ T, ∀ v ∈ squareVertices (sq t), v ∉ S' →
      ∃ r, IsSoleFreeAt sq (retagSign T τ) r v)
    (honCurve : ∀ t ∈ T, ∀ v ∈ squareVertices (sq t), v ∈ S' → ∀ o p,
      Lattice.IsExposed (Set.range sq) v o p → ¬ SeesOneSign sq (retagSign T τ) v o)
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ t, neg (sq t) = (sq t).negSide (ε * retagSign T τ t)) → ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range sq) neg A u fun s => s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range sq) neg A G fun _ => True) :
    IsSampledChain lo hi S' next' sq (retagSign T τ) (retagLevel T lev) := by
  classical
  have hne : ∀ t u v, edgeSign sq (retagSign T τ) t u v ≠ 0 ↔ edgeSign sq τ t u v ≠ 0 :=
    fun t u v => by rw [edgeSign_retag]; split_ifs <;> simp
  have hout : ∀ {t}, t ∉ T → ∀ u v,
      edgeSign sq (retagSign T τ) t u v = edgeSign sq τ t u v :=
    fun ht u v => by rw [edgeSign_retag, if_neg ht]
  have hin : ∀ {t}, t ∈ T → ∀ u v,
      edgeSign sq (retagSign T τ) t u v = -edgeSign sq τ t u v :=
    fun ht u v => by rw [edgeSign_retag, if_pos ht]
  have hlin : ∀ {t}, t ∈ T → retagLevel T lev t = 1 := fun ht => if_pos ht
  have hlout : ∀ {t}, t ∉ T → retagLevel T lev t = lev t := fun ht => if_neg ht
  -- an edge of a retagged square has it and one more
  have htwo : ∀ t ∈ T, ∀ u v, edgeSign sq τ t u v ≠ 0 → ∃ r, r ≠ t ∧ edgeSign sq τ r u v ≠ 0 ∧
      (∀ a, edgeSign sq τ a u v ≠ 0 → a = t ∨ a = r) ∧
      ((curveChain S next u v ≠ 0 ∧ r ∉ T ∧ lev r = 1 ∧
          edgeSign sq τ t u v = curveChain S next u v ∧
          edgeSign sq τ r u v = curveChain S next u v) ∨
        (curveChain S next u v = 0 ∧ lev r = 0 ∧
          edgeSign sq τ r u v = -edgeSign sq τ t u v)) := by
    intro t ht u v htv
    by_cases hc : curveChain S next u v = 0
    · obtain ⟨r, r', hl, hr, hr', hthird⟩ := h.edges u v t hc htv
      have hrr' : r ≠ r' := fun e => hr (by rw [← e] at hr'; omega)
      have hr'0 : edgeSign sq τ r' u v ≠ 0 := by rw [hr']; exact neg_ne_zero.2 hr
      have hmem : t = r ∨ t = r' := by
        by_contra hcon
        rw [not_or] at hcon
        exact hrr' (hno t ht u v hc htv r r' hr hr'0 (Ne.symm hcon.1) (Ne.symm hcon.2))
      rcases hmem with rfl | rfl
      · refine ⟨r', hrr'.symm, hr'0, fun a ha => ?_, .inr ⟨hc, hl ▸ hT t ht, hr'⟩⟩
        by_cases hat : a = t
        · exact .inl hat
        · exact .inr (hno t ht u v hc htv a r' ha hr'0 hat hrr'.symm)
      · refine ⟨r, hrr', hr, fun a ha => ?_,
          .inr ⟨hc, hl.trans (hT t ht), by rw [hr', neg_neg]⟩⟩
        by_cases hat : a = t
        · exact .inl hat
        · exact .inr (hno t ht u v hc htv a r ha hr hat hrr')
    · obtain ⟨t₀, t₁, h₀, h₁, e₀, e₁, hall⟩ := h.knot u v hc
      have h01 : t₁ ≠ t₀ := fun e => by rw [e, h₀] at h₁; omega
      obtain rfl : t = t₀ := (hall t htv).resolve_right fun e => by
        rw [← e, hT t ht] at h₁; omega
      exact ⟨t₁, h01, by rw [e₁]; exact hc, hall, .inl ⟨hc, fun h' => by
        rw [hT t₁ h'] at h₁; omega, h₁, e₀, e₁⟩⟩
  -- the chain at an edge of a retagged square
  have htouch : ∀ t ∈ T, ∀ u v, edgeSign sq τ t u v ≠ 0 → ∀ r, r ≠ t →
      (∀ a, edgeSign sq τ a u v ≠ 0 → a = t ∨ a = r) → curveChain S' next' u v =
        curveChain S next u v - edgeSign sq τ t u v -
          (if r ∈ T then edgeSign sq τ r u v else 0) := by
    intro t ht u v _ r hrt hall
    rw [hchain]
    by_cases hr : r ∈ T
    · rw [if_pos hr, ← Finset.sum_subset (s₁ := {t, r})
        (Finset.insert_subset_iff.2 ⟨ht, Finset.singleton_subset_iff.2 hr⟩)
        fun a _ ha => by
          by_contra hne
          rcases hall a hne with rfl | rfl <;> simp at ha,
        Finset.sum_pair hrt.symm]
      ring
    · rw [if_neg hr, Finset.sum_eq_single t (fun a ha hat => by
        by_contra hne
        exact hr (((hall a hne).resolve_left hat) ▸ ha)) fun hn => absurd ht hn]
      ring
  have huntouched : ∀ u v, (∀ t ∈ T, edgeSign sq τ t u v = 0) →
      curveChain S' next' u v = curveChain S next u v :=
    fun u v hu => by rw [hchain, Finset.sum_eq_zero hu, sub_zero]
  have hsame : ∀ u v, (∀ t ∈ T, edgeSign sq τ t u v = 0) → ∀ a, edgeSign sq τ a u v ≠ 0 →
      a ∉ T := fun u v hu a ha haT => ha (hu a haT)
  -- vertices off the retagged squares
  have hvert : ∀ v, (∀ t ∈ T, v ∉ squareVertices (sq t)) →
      (v ∈ S' ↔ v ∈ S) ∧ ∀ t, v ∈ squareVertices (sq t) → retagSign T τ t = τ t := by
    intro v hv
    refine ⟨?_, fun t ht => if_neg fun h' => hv t h' ht⟩
    have hu : ∀ w, curveChain S' next' v w = curveChain S next v w := fun w =>
      huntouched v w fun t ht => by
        by_contra hne
        exact hv t ht (mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hne))
    have hon : ∀ {R : Finset Vertex} {σ : Equiv.Perm Vertex}, IsCurve R σ → v ∈ R →
        curveChain R σ v (σ v) ≠ 0 := fun hR hvR => by
      simp [curveChain, hvR, hR.not_back v hvR]
    have hoff : ∀ {R : Finset Vertex} {σ : Equiv.Perm Vertex}, IsCurve R σ → v ∉ R →
        ∀ w, curveChain R σ v w = 0 := fun {R σ} hR hvR w => by
      have : ¬ (w ∈ R ∧ σ w = v) := fun ⟨hw, e⟩ => hvR (e ▸ (hR.mem w).1 hw)
      simp [curveChain, hvR, this]
    constructor <;> intro hvR <;> by_contra hvn
    · exact hon hcurve hvR ((hu _).trans (hoff h.curve hvn _))
    · exact hon h.curve hvR ((hu _).symm.trans (hoff hcurve hvn _))
  -- squares on the new curve are within reach
  let Reached : ι → Prop := fun t => ∃ r u v, curveChain S' next' u v ≠ 0 ∧
    edgeSign sq (retagSign T τ) r u v ≠ 0 ∧
      ReflTransGen (TonguePasses S' next' sq (retagSign T τ)) r t
  have hbase : ∀ {t u v}, curveChain S' next' u v ≠ 0 → edgeSign sq τ t u v ≠ 0 → Reached t :=
    fun {t u v} hc ht => ⟨t, u, v, hc, (hne t u v).2 ht, .refl⟩
  have hTreach : ∀ t ∈ T, Reached t := fun t ht => by
    obtain ⟨u, v, hc, htv⟩ := hroot t ht
    exact hbase hc htv
  have hstep : ∀ {a b}, Reached a → TonguePasses S' next' sq (retagSign T τ) a b → Reached b :=
    fun ⟨r, u, v, hc, hr, hp⟩ hab => ⟨r, u, v, hc, hr, hp.tail hab⟩
  refine ⟨h.injective, h.inner, h.margin, hcurve, fun u v => ?_, h.acute, fun u v hc => ?_,
    fun u v t hc ht => ?_, fun t v hv hvS => ?_, fun v hv o p hex => ?_, fun t => ?_, hexact⟩
  · rw [hchain, ← h.boundary, eq_sub_iff_add_eq]
    have hsplit : (Finset.univ.filter fun t => lev t = 0) =
        (Finset.univ.filter fun t => retagLevel T lev t = 0) ∪ T := by
      ext t
      by_cases ht : t ∈ T
      · simp [ht, hT t ht]
      · simp [ht, hlout ht]
    have hdisj : Disjoint (Finset.univ.filter fun t => retagLevel T lev t = 0) T :=
      Finset.disjoint_left.2 fun t ht htT => by simp [hlin htT] at ht
    rw [hsplit, Finset.sum_union hdisj]
    refine congrArg (· + _) (Finset.sum_congr rfl fun t ht => hout ?_ u v)
    exact fun htT => by simp [hlin htT] at ht
  · by_cases hu : ∀ t ∈ T, edgeSign sq τ t u v = 0
    · rw [huntouched u v hu] at hc ⊢
      obtain ⟨t₀, t₁, h₀, h₁, e₀, e₁, hall⟩ := h.knot u v hc
      have n₀ := hsame u v hu t₀ (by rw [e₀]; exact hc)
      have n₁ := hsame u v hu t₁ (by rw [e₁]; exact hc)
      exact ⟨t₀, t₁, by rw [hlout n₀, h₀], by rw [hlout n₁, h₁], by rw [hout n₀, e₀],
        by rw [hout n₁, e₁], fun t ht => hall t ((hne t u v).1 ht)⟩
    · push Not at hu
      obtain ⟨t, ht, htv⟩ := hu
      obtain ⟨r, hrt, hr, hall, hcase⟩ := htwo t ht u v htv
      have hnew := htouch t ht u v htv r hrt hall
      rcases hcase with ⟨-, hrT, -, et, -⟩ | ⟨hc0, hl, er⟩
      · rw [if_neg hrT, et] at hnew
        exact absurd (by omega) hc
      · by_cases hrT : r ∈ T
        · rw [if_pos hrT, hc0, er] at hnew
          exact absurd (by omega) hc
        · rw [if_neg hrT, hc0] at hnew
          exact ⟨r, t, by rw [hlout hrT, hl], hlin ht, by rw [hout hrT, er]; omega,
            by rw [hin ht]; omega, fun a ha => (hall a ((hne a u v).1 ha)).symm⟩
  · by_cases hu : ∀ t ∈ T, edgeSign sq τ t u v = 0
    · rw [huntouched u v hu] at hc
      obtain ⟨r, r', hl, hr, hr', hthird⟩ := h.edges u v t hc ((hne t u v).1 ht)
      have n := hsame u v hu r hr
      have n' := hsame u v hu r' (by rw [hr']; exact neg_ne_zero.2 hr)
      refine ⟨r, r', by rw [hlout n, hlout n', hl], by rw [hout n]; exact hr,
        by rw [hout n, hout n', hr'], fun e he her her' => ?_⟩
      obtain ⟨hlt, huniq⟩ := hthird e ((hne e u v).1 he) her her'
      exact ⟨by rw [hlout n, hlout (hsame u v hu e ((hne e u v).1 he))]; exact hlt,
        fun e' he' => huniq e' ((hne e' u v).1 he')⟩
    · push Not at hu
      obtain ⟨t, ht, htv⟩ := hu
      obtain ⟨r, hrt, hr, hall, hcase⟩ := htwo t ht u v htv
      have hnew := htouch t ht u v htv r hrt hall
      have hpair : ∀ e, edgeSign sq (retagSign T τ) e u v ≠ 0 → e = t ∨ e = r :=
        fun e he => hall e ((hne e u v).1 he)
      rcases hcase with ⟨hc0, hrT, hl, et, er⟩ | ⟨hc0, hl, er⟩
      · exact ⟨t, r, by rw [hlin ht, hlout hrT, hl], (hne t u v).2 htv,
          by rw [hout hrT, hin ht, et, er, neg_neg],
          fun e he het her => absurd (hpair e he) (by simp [het, her])⟩
      · by_cases hrT : r ∈ T
        · exact ⟨t, r, by rw [hlin ht, hlin hrT], (hne t u v).2 htv,
            by rw [hin hrT, hin ht, er], fun e he het her =>
              absurd (hpair e he) (by simp [het, her])⟩
        · rw [if_neg hrT, hc0] at hnew
          exact absurd (by omega) htv
  · by_cases hall : ∀ t' ∈ T, v ∉ squareVertices (sq t')
    · obtain ⟨hS, hτ⟩ := hvert v hall
      obtain ⟨r, hr⟩ := h.free t v hv (hS.not.1 hvS)
      exact ⟨r, hr.congr hτ⟩
    · push Not at hall
      obtain ⟨t', ht', hv'⟩ := hall
      exact hfree t' ht' v hv' hvS
  · by_cases hall : ∀ t' ∈ T, v ∉ squareVertices (sq t')
    · obtain ⟨hS, hτ⟩ := hvert v hall
      rw [seesOneSign_congr hτ]
      exact h.onCurve v (hS.1 hv) o p hex
    · push Not at hall
      obtain ⟨t', ht', hv'⟩ := hall
      exact honCurve t' ht' v hv' hv o p hex
  · obtain ⟨r, u, v, hc, hr, hpath⟩ := h.reach t
    suffices hr' : Reached r by
      have : Reached t := by
        induction hpath with
        | refl => exact hr'
        | @tail a b _ hab ih =>
          by_cases hbT : b ∈ T
          · exact hTreach b hbT
          obtain ⟨x, y, hc0, ha, hb, huniq⟩ := hab
          have hb0 : edgeSign sq τ b x y ≠ 0 := by rw [hb]; exact neg_ne_zero.2 ha
          by_cases hu : ∀ t' ∈ T, edgeSign sq τ t' x y = 0
          · have haT := hsame x y hu a ha
            refine hstep ih ⟨x, y, by rw [huntouched x y hu]; exact hc0,
              by rw [hout haT]; exact ha, by rw [hout haT, hout hbT, hb], fun e he => ?_⟩
            rw [hout haT] at he
            have he0 : edgeSign sq τ e x y ≠ 0 := (hne e x y).1 (by rw [he]; exact ha)
            rw [hout (hsame x y hu e he0)] at he
            exact huniq e he
          · push Not at hu
            obtain ⟨t', ht', htv⟩ := hu
            obtain ⟨s, hst, hs, hall, hcase⟩ := htwo t' ht' x y htv
            obtain rfl : b = s := (hall b hb0).resolve_left fun e => hbT (e ▸ ht')
            rcases hcase with ⟨hc', -⟩ | ⟨-, -, -⟩
            · exact absurd hc0 hc'
            · have hnew := htouch t' ht' x y htv b hst hall
              rw [if_neg hbT, hc0] at hnew
              exact hbase (by rw [hnew]; omega) hb0
      exact this
    by_cases hu : ∀ t' ∈ T, edgeSign sq τ t' u v = 0
    · exact hbase (by rw [huntouched u v hu]; exact hc) hr
    · push Not at hu
      obtain ⟨t', ht', htv⟩ := hu
      obtain ⟨s, hst, hs, hall, hcase⟩ := htwo t' ht' u v htv
      rcases hall r hr with rfl | rfl
      · exact hTreach _ ht'
      rcases hcase with ⟨-, hsT, hl, et, er⟩ | ⟨hc0, -⟩
      · have hnew := htouch t' ht' u v htv r hst hall
        rw [if_neg hsT, et, sub_self, sub_zero] at hnew
        refine hstep (hTreach t' ht') ⟨u, v, hnew, (hne t' u v).2 htv,
          by rw [hout hsT, hin ht', et, er, neg_neg], fun e he => ?_⟩
        rcases hall e ((hne e u v).1 (by rw [he]; exact (hne t' u v).2 htv)) with rfl | rfl
        · rfl
        · rw [hout hsT, hin ht', et, er] at he
          omega
      · exact absurd hc0 hc

end FloerLinks.Detection
