/-
A triangulation by a complex, subdivided at the midpoint of an edge.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.FurtherTheory.RTDefect.BarycentricChange
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.EdgeSubdivision

/-!
# Subdivided triangulations of oriented surfaces

If a complex triangulates an oriented surface, then so does the complex with an edge cut at a new
vertex: the new vertex is at the midpoint of the edge, and every other point keeps its place.

## Main results

* `FurtherTheory.RTDefect.exists_isRealisation_starEdge`: this statement.
-/

open scoped Manifold ContDiff
open Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect AbstractSimplicialComplex

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 1}

/-- The simplices of a complex with a cut edge, in the numbering that puts the new vertex first. -/
theorem image_cons_mem_starEdge {m : ℕ} {K : AbstractSimplicialComplex (Fin m)} {v : Fin m → ℕ}
    (hv : Function.Injective v) (hK : ∀ s, s ∈ K.faces ↔ s.image v ∈ P.faces) {ip iq : Fin m}
    (hab : ip ≠ iq) (he : {ip, iq} ∈ K.faces) {w : ℕ} (hw : w ∉ Set.range v)
    (s : Finset (Fin (m + 1))) :
    s.image (finSuccEquiv m) ∈ (K.splitEdge hab he).faces ↔
      s.image (Fin.cons w v : Fin (m + 1) → ℕ) ∈ (P.starEdge (v ip) (v iq) w).faces := by
  have hmem : ∀ k, k ∈ (s.image (finSuccEquiv m)).eraseNone ↔ k.succ ∈ s := fun k => by
    rw [mem_eraseNone, mem_image]
    exact ⟨fun ⟨i, hi, h⟩ => by
      obtain rfl : i = k.succ := (finSuccEquiv m).injective (h.trans (finSuccEquiv_succ k).symm)
      exact hi, fun h => ⟨_, h, finSuccEquiv_succ k⟩⟩
  have hnone : none ∈ s.image (finSuccEquiv m) ↔ 0 ∈ s := by
    rw [mem_image]
    exact ⟨fun ⟨i, hi, h⟩ => by
      obtain rfl : i = 0 := (finSuccEquiv m).injective (h.trans finSuccEquiv_zero.symm)
      exact hi, fun h => ⟨_, h, finSuccEquiv_zero⟩⟩
  have himg : ∀ u, u ∈ s.image (Fin.cons w v : Fin (m + 1) → ℕ) ↔
      (u = w ∧ 0 ∈ s) ∨ ∃ k, k.succ ∈ s ∧ v k = u := fun u => by
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl ⟨rfl, hi⟩
      | succ k => exact Or.inr ⟨k, hi, (Fin.cons_succ (α := fun _ => ℕ) w v k).symm⟩
    · rintro (⟨rfl, h⟩ | ⟨k, h, rfl⟩)
      · exact ⟨0, h, rfl⟩
      · exact ⟨_, h, Fin.cons_succ (α := fun _ => ℕ) w v k⟩
  have hne : ∀ k, v k ≠ w := fun k h => hw ⟨k, h⟩
  have hvmem : ∀ k, v k ∈ s.image (Fin.cons w v : Fin (m + 1) → ℕ) ↔ k.succ ∈ s := fun k => by
    rw [himg]
    exact ⟨fun h => h.elim (fun h' => absurd h'.1 (hne k)) fun ⟨l, hl, e⟩ => hv e ▸ hl,
      fun h => Or.inr ⟨k, h, rfl⟩⟩
  have hwmem : w ∈ s.image (Fin.cons w v : Fin (m + 1) → ℕ) ↔ 0 ∈ s := by
    rw [himg]
    exact ⟨fun h => h.elim And.right fun ⟨l, _, e⟩ => absurd e (hne l),
      fun h => Or.inl ⟨rfl, h⟩⟩
  have hpar : starParent (v ip) (v iq) w (s.image (Fin.cons w v : Fin (m + 1) → ℕ)) =
      (spread ip iq (s.image (finSuccEquiv m))).image v := by
    ext u
    unfold starParent spread
    simp only [hwmem, hnone]
    split_ifs with h <;> simp only [mem_union, mem_erase, mem_insert, mem_singleton, mem_image,
      hmem, himg]
    · constructor
      · rintro (⟨hu, ⟨h', -⟩ | ⟨k, hk, rfl⟩⟩ | rfl | rfl)
        exacts [absurd h' hu, ⟨k, Or.inl hk, rfl⟩, ⟨ip, Or.inr (Or.inl rfl), rfl⟩,
          ⟨iq, Or.inr (Or.inr rfl), rfl⟩]
      · rintro ⟨k, hk | rfl | rfl, rfl⟩
        exacts [Or.inl ⟨hne k, Or.inr ⟨k, hk, rfl⟩⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · exact ⟨fun h' => h'.elim (fun h'' => absurd h''.2 h) id, Or.inr⟩
  change (_ ∧ _ ∧ _) ↔ _
  rw [mem_faces_starEdge, hpar, hK, image_nonempty]
  simp only [insert_subset_iff, singleton_subset_iff, hmem, hvmem]
  refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨?_, h.1, h.2⟩⟩
  by_contra hs
  rw [not_nonempty_iff_eq_empty] at hs
  subst hs
  exact absurd (mem_faces.1 h.2) (by simp [spread, P.label_empty])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {T : TriangulationB X} {v : Fin T.numVertices → ℕ}
  {o : Manifold.Orientation I X} {p q w : ℕ}

/-- **Cutting an edge of a triangulated oriented surface.**  The complex with the edge `{p, q}`
cut at a new vertex `w` triangulates the same oriented surface, by a triangulation in which a
point has the position that its coordinates give it in the complex, `w` at the midpoint. -/
theorem exists_isRealisation_starEdge (h : IsRealisation P T v o 2)
    (hpq : p ≠ q) (hw : w ∉ P.vertices) (hedge : {p, q} ∈ P.faces) :
    ∃ (T' : TriangulationB X) (v' : Fin T'.numVertices → ℕ),
      IsRealisation (P.starEdge p q w) T' v' o 2 ∧ T'.numVertices = T.numVertices + 1 ∧
      ∀ (z : T'.complex.stdRealization) (y : T.complex.stdRealization),
        (∀ k, y.1 k = ∑ i, z.1 i * starPosition p q w (v' i) (v k)) →
          T'.toHomeomorph z = T.toHomeomorph y := by
  classical
  obtain ⟨⟨h1, hclass⟩, hv, hfaces, hrange, hsign⟩ := h
  obtain ⟨ip, hip⟩ := hrange _ hedge (mem_coe.2 (mem_insert_self p _))
  obtain ⟨iq, hiq⟩ := hrange _ hedge (mem_coe.2 (mem_insert_of_mem (mem_singleton_self q)))
  have hab : ip ≠ iq := fun e => hpq (hip.symm.trans ((congrArg v e).trans hiq))
  have he : ({ip, iq} : Finset (Fin T.numVertices)) ∈ T.complex.faces :=
    (hfaces _).2 (by rw [image_insert, image_singleton, hip, hiq]; exact hedge)
  have hwv : w ∉ Set.range v := by
    rintro ⟨k, rfl⟩
    refine hw ?_
    have := (hfaces {k}).1 (T.singleton_mem k)
    rwa [image_singleton] at this
  have hne : ∀ k, v k ≠ w := fun k hk => hwv ⟨k, hk⟩
  let v' : Fin (T.numVertices + 1) → ℕ := Fin.cons w v
  have hv0 : v' 0 = w := rfl
  have hvs : ∀ k : Fin T.numVertices, v' k.succ = v k := fun k =>
    Fin.cons_succ (α := fun _ => ℕ) w v k
  let x : Fin T.numVertices → ℝ := fun k => starPosition p q w w (v k)
  have hx : ∀ k, x k = ((if k = ip then 1 else 0) + if k = iq then 1 else 0) / 2 := fun k => by
    simp only [x, starPosition, if_true, ← hip, ← hiq, hv.eq_iff]
  have hxe : x ∈ closedFace ({ip, iq} : Finset (Fin T.numVertices)) := by
    refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
    · rw [hx]
      positivity
    · simp only [hx, ← sum_div, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      norm_num
    · simp only [mem_insert, mem_singleton, not_or] at hk
      rw [hx, if_neg hk.1, if_neg hk.2]
      simp
  obtain ⟨hom, -, -, hhom, -⟩ := exists_homeomorph_splitEdge T.complex hab he
    ⟨x, closedFace_subset_realization _ he hxe⟩ hxe (by simp [hx, hab]) (by simp [hx, hab.symm])
  have hfaces' := image_cons_mem_starEdge hv hfaces hab he hwv
  rw [hip, hiq] at hfaces'
  let e := finSuccEquiv T.numVertices
  let K' : AbstractSimplicialComplex (Fin (T.numVertices + 1)) :=
    { faces := {s | s.image e ∈ (T.complex.splitEdge hab he).faces}
      isRelLowerSet_faces := fun {s} hs => ⟨image_nonempty.1 hs.1, fun t hts ht =>
        ((T.complex.splitEdge hab he).isRelLowerSet_faces hs).2 (image_subset_image hts)
          (ht.image e)⟩
      singleton_mem := fun i => by
        show ({i} : Finset _).image e ∈ (T.complex.splitEdge hab he).faces
        rw [image_singleton]
        exact (T.complex.splitEdge hab he).singleton_mem _ }
  have hcl : ∀ (s : Finset (Fin (T.numVertices + 1))) (z : Fin (T.numVertices + 1) → ℝ),
      z ∈ closedFace s ↔ z ∘ e.symm ∈ closedFace (s.image e) := fun s z => by
    refine and_congr (and_congr ⟨fun h i => h _, fun h i => ?_⟩
      (by rw [← Equiv.sum_comp e.symm z]; rfl)) ⟨fun h i hi => h _ fun hs => hi ?_,
        fun h i hi => ?_⟩
    · simpa using h (e i)
    · exact mem_image.2 ⟨_, hs, e.apply_symm_apply i⟩
    · simpa using h (e i) (by simpa using hi)
  have hfwd : ∀ z : K'.stdRealization,
      z.1 ∘ e.symm ∈ (T.complex.splitEdge hab he).stdRealization := fun z => by
    obtain ⟨s, hs, hz⟩ := Set.mem_iUnion₂.1 z.2
    exact Set.mem_iUnion₂.2 ⟨_, hs, (hcl s z.1).1 hz⟩
  have hbwd : ∀ z : (T.complex.splitEdge hab he).stdRealization,
      z.1 ∘ e ∈ K'.stdRealization := fun z => by
    obtain ⟨s, hs, hz⟩ := Set.mem_iUnion₂.1 z.2
    have e' : (s.image e.symm).image e = s := by simp [image_image]
    refine Set.mem_iUnion₂.2 ⟨s.image e.symm,
      show (s.image e.symm).image e ∈ (T.complex.splitEdge hab he).faces from e'.symm ▸ hs,
      (hcl _ _).2 ?_⟩
    rw [e', show (z.1 ∘ e) ∘ e.symm = z.1 from funext fun i => by simp]
    exact hz
  let reindex : K'.stdRealization ≃ₜ (T.complex.splitEdge hab he).stdRealization :=
    { toFun := fun z => ⟨z.1 ∘ e.symm, hfwd z⟩
      invFun := fun z => ⟨z.1 ∘ e, hbwd z⟩
      left_inv := fun z => Subtype.ext (funext fun i => by simp)
      right_inv := fun z => Subtype.ext (funext fun i => by simp)
      continuous_toFun := ((Pi.continuous_precomp _).comp continuous_subtype_val).subtype_mk hfwd
      continuous_invFun := ((Pi.continuous_precomp _).comp continuous_subtype_val).subtype_mk hbwd }
  let T' : TriangulationB X :=
    TriangulationB.ofHomeomorph K' ((reindex.trans hom).trans T.toHomeomorph)
  let Φ : (Fin (T.numVertices + 1) → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun k =>
      ∑ i, starPosition p q w (v' i) (v k) • ContinuousLinearMap.proj i
  have hΦ' : ∀ z k, Φ z k = ∑ i, z i * starPosition p q w (v' i) (v k) := fun z k => by
    simp [Φ, mul_comm]
  have hΦ : ∀ z k, Φ z k = z (Fin.succ k) + z 0 * x k := fun z k => by
    rw [hΦ', Fin.sum_univ_succ]
    simp only [hv0, hvs]
    rw [sum_eq_single k (fun i _ hi => by simp [starPosition, hne i, hv.ne hi.symm]) (by simp)]
    simp [starPosition, hne k, x]
    ring
  have happly : ∀ (z : K'.stdRealization) (y : T.complex.stdRealization),
      y.1 = Φ z.1 → T'.toHomeomorph z = T.toHomeomorph y := fun z y hy => by
    refine congrArg T.toHomeomorph (Subtype.ext (funext fun k => ?_))
    rw [hy, hΦ]
    refine (hhom (reindex z) k).trans ?_
    show z.1 (e.symm (some k)) + z.1 (e.symm none) * x k = _
    simp [e]
  have hpar : ∀ {s : Finset (Fin (T.numVertices + 1))}, s ∈ K'.faces →
      spread ip iq (s.image e) ∈ T.complex.faces := fun hs => hs.2.2
  have hΦface : ∀ {s : Finset (Fin (T.numVertices + 1))}, s ∈ K'.faces → ∀ {z}, z ∈ closedFace s →
      Φ z ∈ closedFace (spread ip iq (s.image e)) := by
    intro s hs z hz
    refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
    · rw [hΦ]
      exact add_nonneg (hz.1.1 _) (mul_nonneg (hz.1.1 _) (hxe.1.1 k))
    · simp only [hΦ, sum_add_distrib, ← mul_sum, hxe.1.2, mul_one]
      have := hz.1.2
      rw [Fin.sum_univ_succ] at this
      linarith
    · have hks : k.succ ∉ s := fun h' => hk (mem_spread_of_some_mem
        (mem_image.2 ⟨_, h', finSuccEquiv_succ k⟩))
      rw [hΦ, hz.2 _ hks, zero_add]
      by_cases h0 : (0 : Fin (T.numVertices + 1)) ∈ s
      · have hn : none ∈ s.image e := mem_image.2 ⟨_, h0, finSuccEquiv_zero⟩
        rw [hxe.2 k fun h' => hk (by simp only [spread, if_pos hn]; exact mem_union_right _ h'),
          mul_zero]
      · rw [hz.2 _ h0, zero_mul]
  refine ⟨T', v', ⟨⟨h1, fun s hs => ?_⟩, ?_, fun s => hfaces' s, fun t ht => ?_,
    fun a ha hs => ?_⟩, rfl, fun z y hy => happly z y (funext fun k => (hy k).trans (hΦ' _ k).symm)⟩
  · obtain ⟨g, hg, hgc, hgi⟩ := hclass _ (hpar hs)
    refine ⟨g ∘ Φ, fun z hz => ?_, hgc.comp Φ.contMDiff.contMDiffOn fun z hz => hΦface hs hz,
      fun z hz L hL d hd hsum hLd => ?_⟩
    · exact (hg ⟨_, closedFace_subset_realization _ (hpar hs) (hΦface hs hz)⟩
        (hΦface hs hz)).trans (happly z
          ⟨Φ z.1, closedFace_subset_realization _ (hpar hs) (hΦface hs hz)⟩ rfl).symm
    · have hzf := hΦface hs hz
      have hg' := ((hgc (Φ z) hzf).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
      have heq := TriangulationB.mfderivWithin_eq_on_directions hz hd hsum hL
        (hg'.comp z Φ.hasMFDerivAt.hasMFDerivWithinAt fun u hu => hΦface hs hu)
      have hd' : ∀ k, k ∉ spread ip iq (s.image e) → Φ d k = 0 := fun k hk => by
        have hks : k.succ ∉ s := fun h' => hk (mem_spread_of_some_mem
          (mem_image.2 ⟨_, h', finSuccEquiv_succ k⟩))
        rw [hΦ, hd _ hks, zero_add]
        by_cases h0 : (0 : Fin (T.numVertices + 1)) ∈ s
        · have hn : none ∈ s.image e := mem_image.2 ⟨_, h0, finSuccEquiv_zero⟩
          rw [hxe.2 k fun h' => hk (by simp only [spread, if_pos hn]; exact mem_union_right _ h'),
            mul_zero]
        · rw [hd _ h0, zero_mul]
      have hsum' : ∑ k, Φ d k = 0 := by
        simp only [hΦ, sum_add_distrib, ← mul_sum, hxe.1.2, mul_one]
        rw [Fin.sum_univ_succ] at hsum
        linarith
      have hzero := hgi _ hzf _ hg' (Φ d) hd' hsum' (heq.symm.trans hLd)
      have h0 : d 0 = 0 := by
        by_contra hd0
        have hcard := hs.2.1
        refine hcard fun k hk => mem_eraseNone.2 (mem_image.2 ⟨k.succ, ?_, finSuccEquiv_succ k⟩)
        by_contra hks
        have := congrFun hzero k
        rw [hΦ, hd _ hks, zero_add] at this
        have hxk : x k ≠ 0 := by
          rcases mem_insert.1 hk with rfl | hk'
          · simp [hx, hab]
          · rw [mem_singleton.1 hk']
            simp [hx, hab.symm]
        exact (mul_ne_zero hd0 hxk) this
      refine funext fun i => ?_
      induction i using Fin.cases with
      | zero => exact h0
      | succ k =>
        have := congrFun hzero k
        rw [hΦ, h0, zero_mul, add_zero] at this
        exact this
  · exact Fin.cons_injective_iff.2 ⟨hwv, hv⟩
  · intro u hu
    by_cases huw : u = w
    · exact ⟨0, huw.symm⟩
    · have hpar' := (mem_faces_starEdge.1 ht).2
      obtain ⟨k, hk⟩ := hrange _ hpar' (mem_coe.2 (show u ∈ starParent p q w t by
        unfold starParent
        split_ifs
        · exact mem_union_left _ (mem_erase.2 ⟨huw, hu⟩)
        · exact hu))
      exact ⟨k.succ, (hvs k).trans hk⟩
  · set t := univ.image (v' ∘ a) with htdef
    have htc : t.card = 3 := by
      rw [htdef, card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin]
    have htf : t ∈ (P.starEdge p q w).faces := by
      rw [htdef, ← image_image]
      exact (hfaces' _).1 hs
    obtain ⟨hnot, hsf⟩ := mem_faces_starEdge.1 htf
    have hTop : (P.starEdge p q w).IsTop t := by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (mem_faces.1 htf)
      refine ⟨l, hl, ?_⟩
      have := (P.starEdge p q w).card_le hl
      have hlast := l.1.isLt
      omega
    obtain ⟨hsT, hsc⟩ := isTop_starParent hTop
    rw [htc] at hsc
    set s₀ := starParent p q w t with hs₀
    have hc' : ∀ j : Fin 3, ∃ k, v k = s₀.orderEmbOfFin hsc j := fun j =>
      hrange _ hsT.mem_faces (mem_coe.2 (orderEmbOfFin_mem s₀ hsc j))
    choose cc hcc using hc'
    have hccv : v ∘ cc = s₀.orderEmbOfFin hsc := funext hcc
    have hcim : univ.image (v ∘ cc) = s₀ := by rw [hccv]; exact image_orderEmbOfFin_univ s₀ hsc
    have hct : univ.image cc ∈ T.faces := by
      rw [hfaces, image_image, hcim]
      exact hsT.mem_faces
    have hold := hsign cc (hccv ▸ (s₀.orderEmbOfFin hsc).strictMono) hct
    rw [hcim] at hold
    have hta : v' ∘ a = t.orderEmbOfFin htc :=
      orderEmbOfFin_unique htc (fun i => mem_image_of_mem _ (mem_univ i)) ha
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => starPosition p q w (v' (a i)) (v (cc j))
    have hsupp : ∀ i u, u ∉ s₀ → starPosition p q w (v' (a i)) u = 0 := fun i u hu => by
      have hit : v' (a i) ∈ t := mem_image_of_mem _ (mem_univ i)
      rw [hs₀, starParent] at hu
      unfold starPosition
      split_ifs with hiw
      · rw [if_pos (hiw ▸ hit)] at hu
        simp only [mem_union, mem_insert, mem_singleton, not_or] at hu
        simp [hu.2.1, hu.2.2]
      · refine Pi.single_eq_of_ne (fun he' => hu ?_) _
        subst he'
        split_ifs
        · exact mem_union_left _ (mem_erase.2 ⟨hiw, hit⟩)
        · exact hit
    have hM : ∀ i, starPosition p q w (v' (a i)) =
        ∑ j, M i j • (Pi.single (s₀.orderEmbOfFin hsc j) 1 : ℕ → ℝ) := fun i => by
      funext u
      rw [Finset.sum_apply]
      by_cases hu : u ∈ s₀
      · obtain ⟨j, rfl⟩ : ∃ j, s₀.orderEmbOfFin hsc j = u :=
          Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hu)
        rw [sum_eq_single j (fun l _ hl => by
          simp [Pi.single_eq_of_ne ((s₀.orderEmbOfFin hsc).injective.ne hl.symm)]) (by simp)]
        simp [M, hcc]
      · rw [hsupp i u hu]
        refine (sum_eq_zero fun j _ => ?_).symm
        have : u ≠ s₀.orderEmbOfFin hsc j := fun e' => hu (e' ▸ orderEmbOfFin_mem s₀ hsc j)
        simp [Pi.single_eq_of_ne this]
    have hdet := starEdge_orientation hpq hw hedge s₀ t 3 hsc htc M hsT hTop fun i => by
      rw [← hta]
      exact hM i
    have hrow : ∀ i, ∑ j, M i j = 1 := fun i => by
      have hsum : ∑ u ∈ s₀, starPosition p q w (v' (a i)) u = 1 := by
        have hit : v' (a i) ∈ t := mem_image_of_mem _ (mem_univ i)
        unfold starPosition
        split_ifs with hiw
        · have hmem : ({p, q} : Finset ℕ) ⊆ s₀ := by
            rw [hs₀, starParent, if_pos (hiw ▸ hit)]
            exact subset_union_right
          rw [← sum_div, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (hmem (by simp)),
            if_pos (hmem (by simp))]
          norm_num
        · rw [sum_pi_single', if_pos]
          by_contra hu
          have := hsupp i _ hu
          simp [starPosition, hiw] at this
      rw [← hsum, ← hcim, sum_image fun _ _ _ _ e' => ?_]
      · rfl
      · exact (s₀.orderEmbOfFin hsc).injective (by simpa [← hcc] using e')
    refine hasSimplexSign_of_barycentric hold (fun i j e' => ha.injective (congrArg v' e')) hs M
      (fun i j => ?_) hrow (fun b b' hm hm' hb => happly _ _ ?_) hdet
    · simp only [M, Matrix.of_apply, starPosition]
      split_ifs
      · positivity
      · rw [Pi.single_apply]
        positivity
    · funext k
      change (stdSimplex.map cc b' : Fin T.numVertices → ℝ) k =
        Φ (stdSimplex.map a b : Fin (T.numVertices + 1) → ℝ) k
      rw [hΦ']
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, sum_mul, hb]
      rw [sum_comm, ← Finset.sum_fiberwise univ a fun i =>
        ∑ j ∈ univ with cc j = k, (b : Fin 3 → ℝ) i * M i j]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l hl => ?_
      obtain rfl := (mem_filter.1 hl).2
      rw [← mul_sum]
      congr 1
      have := congrFun (hM l) (v k)
      rw [Finset.sum_apply] at this
      rw [this, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [← hcc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hjk : cc j = k
      · simp [hjk]
      · simp [hjk, hv.ne (Ne.symm hjk)]

end FurtherTheory.RTDefect

end
