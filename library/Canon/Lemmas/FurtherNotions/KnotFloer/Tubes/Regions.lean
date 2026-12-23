/-
The regions of pushed circles on a surface with tubes.
-/
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Plumbing

/-!
# The regions of pushed circles

The lower circles of the diagram of a link are pushed over the further points.  Then both ends of
every tube lie in the region of a basepoint of the old diagram, and every such region has an end of
a tube.  On the surface with the tubes, which has one basepoint, all tubes run in the region of
that basepoint.

## Main results

* `FurtherNotions.KnotFloer.IsPlumbing.apply_eq`: the tubes join all regions of the upper circles.
* `FurtherNotions.KnotFloer.regions_pushed`: the regions after the push.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- Small numbers have large cosines. -/
theorem cos_lt_cos_of_abs_lt {ε b : ℝ} (hε : ε < 1) (hb : |b| < ε) : Real.cos ε < Real.cos b :=
  (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg b)
    (by linarith [Real.pi_gt_three]) hb).trans_eq (Real.cos_abs b)

/-- A function off a closed set that depends only on the component is continuous. -/
theorem continuousOn_of_component {X Y : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [TopologicalSpace Y] {A : Set X} (hA : IsClosed A) {χ : X → Y}
    (h : ∀ x ∉ A, ∀ y ∈ connectedComponentIn Aᶜ x, χ y = χ x) : ContinuousOn χ Aᶜ := fun x hx =>
  ((continuousAt_const (y := χ x)).congr (Filter.eventually_of_mem
    (hA.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx))
    fun y hy => (h x hx y hy).symm)).continuousWithinAt

section

variable {D : PointedDiagram} {w z : D.Surface} {ε : ℝ} {G : ℝ × ℝ → D.Surface}

/-- Near the second coordinate circle, the image of a point determines its first coordinate. -/
theorem IsTorusPiece.fst_eq_of_mem_Icc (h : IsTorusPiece D w z ε G) {p q : ℝ × ℝ} (hp : p ∈ cross ε)
    (hq : q ∈ cross ε) (hp' : p.1 ∈ Icc (-1) 1) (hq' : q.1 ∈ Icc (-1) 1) (hpq : G p = G q) :
    p.1 = q.1 :=
  Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) hp' hq' ((h.eq_iff p hp q hq).1 hpq).1

/-- The two points are distinct. -/
theorem IsTorusPiece.ne (h : IsTorusPiece D w z ε G) (hε : 0 < ε) (hε' : ε < 1) : w ≠ z := by
  have h0 := cos_lt_cos_of_abs_lt hε' (abs_zero.trans_lt hε)
  rw [h.w_eq, h.z_eq]
  intro he
  have : -(ε / 2) = ε / 2 := h.fst_eq_of_mem_Icc (Or.inr h0) (Or.inr h0) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ he
  linarith

/-- The first coordinate circle misses the upper circles near the points. -/
theorem IsTorusPiece.notMem_upper (h : IsTorusPiece D w z ε G) (hε : 0 < ε) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) : G (t, 0) ∉ ⋃ j, range (D.upper j) := fun hn => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hn
  exact disjoint_left.1 (h.disjoint_upper j) hj ⟨_, ⟨ht, neg_lt_zero.2 hε, hε⟩, rfl⟩

/-- The first coordinate circle meets the lower circles only at the crossing with the second. -/
theorem IsTorusPiece.notMem_lower (h : IsTorusPiece D w z ε G) (hε : 0 < ε) (hε' : ε < 1) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) (ht0 : t ≠ 0) : G (t, 0) ∉ ⋃ i, range (D.lower i) := fun hn => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hn
  obtain ⟨k, hk, hk'⟩ := h.exists_lower
  have h0 := cos_lt_cos_of_abs_lt hε' (abs_zero.trans_lt hε)
  by_cases hik : i = k
  · obtain ⟨s, hs⟩ := hk ▸ hik ▸ hi
    exact ht0 (h.fst_eq_of_mem_Icc (Or.inr h0) (Or.inl h0) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by simp) hs.symm)
  · exact disjoint_left.1 (hk' i hik) hi ⟨_, Or.inr h0, rfl⟩

end

variable {l : ℕ} {P : Link.LinkPointed l} {ε : ℝ} {G : Fin l → ℝ × ℝ → P.D.Surface}
  {E : PointedDiagram} {f : OpenPartialHomeomorph P.D.Surface E.Surface}
  {R : Set (P.D.Surface × P.D.Surface)}
  {φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface}

/-- The two points of a component are in one region of the upper circles. -/
theorem IsTorusPiece.mem_connectedComponentIn_upper {D : PointedDiagram} {w z : D.Surface}
    {G : ℝ × ℝ → D.Surface} (h : IsTorusPiece D w z ε G) (hε : 0 < ε) (hε' : ε < 1) :
    z ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ w := by
  have hc : ContinuousOn (fun t : ℝ => G (t, 0)) (Ioo (-ε) ε) :=
    h.contMDiffOn.continuousOn.comp (by fun_prop) fun t _ =>
      Or.inr (cos_lt_cos_of_abs_lt hε' (abs_zero.trans_lt hε))
  refine (isPreconnected_Ioo.image _ hc).subset_connectedComponentIn
    ⟨-(ε / 2), ⟨by linarith, by linarith⟩, h.w_eq.symm⟩ ?_
    ⟨ε / 2, ⟨by linarith, by linarith⟩, h.z_eq.symm⟩
  rintro _ ⟨t, ht, rfl⟩
  exact h.notMem_upper hε ht

/-- **The tubes join everything.**  When the new diagram has one basepoint, a function on the
components of the link with equal values at the ends of every tube is constant. -/
theorem IsPlumbing.apply_eq (hε : 0 < ε) (hε' : ε < 1)
    (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c)) (hf : IsPlumbing f R)
    (hR : ∀ r ∈ R, r.1 ∈ range P.w ∧ r.2 ∈ range P.z)
    (hs : (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) ⊆ f.source) (hk : E.k = 1)
    (hup : (range fun i => range (E.upper i)) = (range fun i => range (f ∘ P.D.upper i)))
    {χ : Fin l → Bool} (hχ : ∀ c c', (P.w c, P.z c') ∈ R → χ c = χ c') (c c' : Fin l) :
    χ c = χ c' := by
  classical
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  set U := ⋃ j, range (P.D.upper j)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (P.D.upper_isSmoothEmbedding j).isEmbedding.continuous).isClosed
  have hwU : ∀ c, P.w c ∉ U := fun c =>
    (hG c).w_eq ▸ (hG c).notMem_upper hε ⟨by linarith, by linarith⟩
  have huniq : ∀ c c', P.w c' ∈ connectedComponentIn Uᶜ (P.w c) → c' = c := fun c c' h => by
    obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self c
    obtain ⟨m', hm'⟩ := P.range_w ▸ mem_range_self c'
    refine P.w_injective (hm'.symm.trans ((congrArg P.D.w
      ((P.D.upper_component (P.w c) (hwU c)).unique ?_ ?_)).trans hm))
    · rwa [hm']
    · rw [hm]
      exact mem_connectedComponentIn (hwU c)
  let χ₁ : P.D.Surface → Bool := fun x =>
    decide (∃ c, χ c = true ∧ P.w c ∈ connectedComponentIn Uᶜ x)
  have hχ₁ : ∀ x ∉ U, ∀ y ∈ connectedComponentIn Uᶜ x, χ₁ y = χ₁ x := fun x hx y hy => by
    simp only [χ₁, connectedComponentIn_eq hy]
  have hw₁ : ∀ c, χ₁ (P.w c) = χ c := fun c => by
    cases h : χ c
    · refine decide_eq_false fun ⟨c', hc', hc⟩ => ?_
      rw [huniq c c' hc, h] at hc'
      exact Bool.noConfusion hc'
    · exact decide_eq_true ⟨c, h, mem_connectedComponentIn (hwU c)⟩
  have hz₁ : ∀ c, χ₁ (P.z c) = χ c := fun c =>
    (hχ₁ _ (hwU c) _ ((hG c).mem_connectedComponentIn_upper hε hε')).trans (hw₁ c)
  obtain ⟨χ₂, h1, h2⟩ := hf.exists_push U hU (subset_union_right.trans hs) χ₁
    (continuousOn_of_component hU hχ₁) fun r hr => by
      obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := hR r hr
      rw [← hc, ← hc', hw₁, hz₁]
      exact hχ c c' (by rwa [hc, hc'])
  have hE : IsPreconnected (f '' U)ᶜ := by
    rw [← iUnion_range_of_range_eq hup]
    exact MOV.isPreconnected_of_component hk E.upper_component
  have : Nontrivial P.D.Surface := ⟨_, _, (hG c).ne hε hε'⟩
  have hdense : Dense f.source := by
    rw [hf.source_eq, compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite ((hf.finite.image _).union (hf.finite.image _))
  have hnear : ∀ c, ∃ x ∈ f.source, x ∉ U ∧ χ₁ x = χ c := fun c => by
    obtain ⟨x, hx, hxs⟩ := hdense.inter_open_nonempty _
      (hU.isOpen_compl.connectedComponentIn (x := P.w c)) ⟨_, mem_connectedComponentIn (hwU c)⟩
    exact ⟨x, hxs, connectedComponentIn_subset _ _ hx, (hχ₁ _ (hwU c) x hx).trans (hw₁ c)⟩
  have hf' : ∀ x ∈ f.source, x ∉ U → f x ∈ (f '' U)ᶜ := fun x hx hxU ⟨y, hy, hyx⟩ =>
    hxU (f.injOn (hs (Or.inr hy)) hx hyx ▸ hy)
  obtain ⟨x, hx, hxU, h3⟩ := hnear c
  obtain ⟨x', hx', hxU', h3'⟩ := hnear c'
  rw [← h3, ← h3', ← h2 x hx, ← h2 x' hx']
  exact hE.constant h1 (hf' x hx hxU) (hf' x' hx' hxU')

/-- The push fixes the basepoints. -/
theorem apply_w_eq (hε : 0 < ε) (hε' : ε < 1) (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c))
    (hd : Pairwise fun c c' => Disjoint (G c '' cross ε) (G c' '' cross ε))
    (hφ : ∀ x, φ x ≠ x → ∃ c, x ∈ G c '' (Ioo (-(ε / 2)) ε ×ˢ Ioo (-(ε / 2)) (ε / 2)))
    (c : Fin l) : φ (P.w c) = P.w c := by
  by_contra h
  obtain ⟨c', p, hp, hpw⟩ := hφ _ h
  have h0 := cos_lt_cos_of_abs_lt hε' (abs_zero.trans_lt hε)
  have hpc : p ∈ cross ε := Or.inr (cos_lt_cos_of_abs_lt hε'
    (abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩))
  rw [(hG c).w_eq] at hpw
  obtain rfl : c' = c := by_contra fun hc =>
    disjoint_left.1 (hd hc) ⟨p, hpc, rfl⟩ ⟨_, Or.inr h0, hpw.symm⟩
  exact hp.1.1.ne' ((hG c').fst_eq_of_mem_Icc hpc (Or.inr h0)
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    ⟨by linarith, by linarith⟩ hpw)

/-- The push moves the further point of a component next to the basepoint. -/
theorem exists_isPreconnected_push (hε : 0 < ε) (hε' : ε < 1)
    (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c))
    (hφz : ∀ c, φ (P.z c) ∈ G c '' (Ioo (-(ε / 2)) 0 ×ˢ {0})) (c : Fin l) :
    ∃ C : Set P.D.Surface, IsPreconnected C ∧ P.w c ∈ C ∧ φ (P.z c) ∈ C ∧
      C ⊆ ((⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j))ᶜ := by
  obtain ⟨⟨s, t⟩, ⟨hs, ht : t = 0⟩, hst⟩ := hφz c
  subst ht
  have hc : ContinuousOn (fun t : ℝ => G c (t, 0)) (Ico (-(ε / 2)) 0) :=
    (hG c).contMDiffOn.continuousOn.comp (by fun_prop) fun t _ =>
      Or.inr (cos_lt_cos_of_abs_lt hε' (abs_zero.trans_lt hε))
  refine ⟨_, isPreconnected_Ico.image _ hc, ⟨-(ε / 2), ⟨le_rfl, by linarith⟩, (hG c).w_eq.symm⟩,
    ⟨s, ⟨hs.1.le, hs.2⟩, hst⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ (h | h)
  · exact (hG c).notMem_lower hε hε' ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.2.ne h
  · exact (hG c).notMem_upper hε ⟨by linarith [ht.1], by linarith [ht.2]⟩ h

/-- **The regions of the pushed circles.**  Every end of a tube is in the region of a basepoint of
the old diagram after the push, every such region has one, and on the new surface all cores of tubes
are in the region of the basepoint. -/
theorem regions_pushed (hε : 0 < ε) (hε' : ε < 1)
    (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c))
    (hd : Pairwise fun c c' => Disjoint (G c '' cross ε) (G c' '' cross ε)) (hf : IsPlumbing f R)
    (hR : ∀ r ∈ R, r.1 ∈ range P.w ∧ r.2 ∈ range P.z) (hRne : R.Nonempty)
    (hs : (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) ⊆ f.source) (hk : E.k = 1)
    (hlo : (range fun i => range (E.lower i)) = (range fun i => range (f ∘ P.D.lower i)))
    (hup : (range fun i => range (E.upper i)) = (range fun i => range (f ∘ P.D.upper i)))
    (hw : range E.w = f '' (range P.w \ Prod.fst '' R))
    (hφ : ∀ x, φ x ≠ x → ∃ c, x ∈ G c '' (Ioo (-(ε / 2)) ε ×ˢ Ioo (-(ε / 2)) (ε / 2)))
    (hφz : ∀ c, φ (P.z c) ∈ G c '' (Ioo (-(ε / 2)) 0 ×ˢ {0})) :
    (∀ x ∉ f.source, ∃ c, φ x ∈ connectedComponentIn
      ((⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j))ᶜ (P.w c)) ∧
    (∀ c, ∃ x ∉ f.source, φ x ∈ connectedComponentIn
      ((⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j))ᶜ (P.w c)) ∧
    ∀ y ∉ f.target, ∀ m, y ∈ connectedComponentIn
      ((⋃ i, range (pushed f φ E.lower i)) ∪ ⋃ j, range (E.upper j))ᶜ (E.w m) := by
  choose C hC hwC hzC hCs using exists_isPreconnected_push hε hε' hG hφz
  have hφw := apply_w_eq hε hε' hG hd hφ
  have hfoot : ∀ x ∉ f.source, ∃ c, φ x ∈ C c ∧ (x = P.w c ∨ x = P.z c) := fun x hx => by
    rw [hf.source_eq, notMem_compl_iff] at hx
    obtain ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ := hx
    · obtain ⟨c, hc⟩ := (hR r hr).1
      exact ⟨c, by rw [← hc, hφw]; exact hwC c, .inl hc.symm⟩
    · obtain ⟨c, hc⟩ := (hR r hr).2
      exact ⟨c, hc ▸ hzC c, .inr hc.symm⟩
  refine ⟨fun x hx => ?_, fun c => ?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := hfoot x hx
    exact ⟨c, (hC c).subset_connectedComponentIn (hwC c) (hCs c) hc⟩
  · by_contra! hn
    have hCc := (hC c).subset_connectedComponentIn (hwC c) (hCs c)
    have hwc : P.w c ∈ f.source := by_contra fun h => hn _ h (hCc (by rw [hφw]; exact hwC c))
    have hzc : P.z c ∈ f.source := by_contra fun h => hn _ h (hCc (hzC c))
    have hw' : ∀ a b, (P.w a, P.z b) ∈ R → a ≠ c ∧ b ≠ c := fun a b h => by
      rw [hf.source_eq] at hwc hzc
      constructor
      · rintro rfl
        exact hwc (.inl ⟨_, h, rfl⟩)
      · rintro rfl
        exact hzc (.inr ⟨_, h, rfl⟩)
    obtain ⟨r, hr⟩ := hRne
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hR r hr
    have hab : (P.w a, P.z b) ∈ R := by rwa [ha, hb]
    have := hf.apply_eq hε hε' hG hR hs hk hup (χ := fun c' => decide (c' = c))
      (fun a b h => by simp [hw' a b h]) a c
    simp [hw' a b hab] at this
  · have hwz : ∀ a b, P.w a ≠ P.z b := fun a b h => by
      by_cases hab : a = b
      · exact (hG b).ne hε hε' (hab ▸ h)
      · have h0 := cos_lt_cos_of_abs_lt hε' (abs_zero.trans_lt hε)
        exact disjoint_left.1 (hd hab) ⟨_, Or.inr h0, (hG a).w_eq.symm⟩
          ⟨_, Or.inr h0, (hG b).z_eq.symm.trans h.symm⟩
    set L := ⋃ i, range (P.D.lower i)
    set U := ⋃ j, range (P.D.upper j)
    have hL : IsClosed L := isClosed_iUnion_of_finite fun i =>
      (isCompact_range (P.D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed
    have hU : IsClosed U := isClosed_iUnion_of_finite fun j =>
      (isCompact_range (P.D.upper_isSmoothEmbedding j).isEmbedding.continuous).isClosed
    have hLA : φ.symm '' L ⊆ f.source := by
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      obtain ⟨c, hc, -⟩ := hfoot _ h
      rw [φ.apply_symm_apply] at hc
      exact hCs c hc (.inl hx)
    have hAs : φ.symm '' L ∪ U ⊆ f.source := union_subset hLA (subset_union_right.trans hs)
    have hA : IsClosed (φ.symm '' L ∪ U) := (φ.symm.toHomeomorph.isClosedMap _ hL).union hU
    have hfA : (⋃ i, range (pushed f φ E.lower i)) ∪ ⋃ j, range (E.upper j) =
        f '' (φ.symm '' L ∪ U) := by
      rw [image_union, ← iUnion_range_of_range_eq hup, iUnion_range_of_range_eq
        (f := f ∘ φ.symm ∘ f.symm) (a := E.lower) (b := pushed f φ E.lower) rfl,
        iUnion_range_of_range_eq hlo, image_comp, image_comp,
        LeftInvOn.image_image fun x hx => f.left_inv (hs (.inl hx))]
    have hCA : ∀ c, φ.symm '' C c ⊆ (φ.symm '' L ∪ U)ᶜ := by
      rintro c _ ⟨x, hx, rfl⟩ (⟨x', hx', he⟩ | hU')
      · exact hCs c hx (.inl (φ.symm.injective he ▸ hx'))
      · by_cases h : φ (φ.symm x) = φ.symm x
        · rw [← h, φ.apply_symm_apply] at hU'
          exact hCs c hx (.inr hU')
        · obtain ⟨c', p, hp, hpx⟩ := hφ _ h
          obtain ⟨j, hj⟩ := mem_iUnion.1 hU'
          exact disjoint_left.1 ((hG c').disjoint_upper j) hj ⟨p,
            ⟨⟨by linarith [hp.1.1], hp.1.2⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩, hpx⟩
    have hwA : ∀ c, P.w c ∈ φ.symm '' C c := fun c =>
      ⟨_, hwC c, (congrArg φ.symm (hφw c).symm).trans (φ.symm_apply_apply _)⟩
    have hfA' : IsClosed (f '' (φ.symm '' L ∪ U)) :=
      (hA.isCompact.image_of_continuousOn (f.continuousOn.mono hAs)).isClosed
    have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ _
    classical
    intro y hy m
    rw [hfA]
    obtain ⟨χ, h1, h2, h3, h4⟩ := hf.exists_pull _ hA hAs
      (fun y => decide (y ∈ connectedComponentIn (f '' (φ.symm '' L ∪ U))ᶜ (E.w m)))
      (continuousOn_of_component hfA' fun x hx x' hx' => decide_eq_decide.2 ⟨fun h => by
        rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hx']
        exact mem_connectedComponentIn hx, fun h => by rwa [connectedComponentIn_eq h]⟩)
    have hχ : ∀ c, χ (P.z c) = χ (P.w c) := fun c =>
      ((hC c).image _ φ.symm.continuous.continuousOn).constant (h1.mono (hCA c))
        ⟨_, hzC c, φ.symm_apply_apply _⟩ (hwA c)
    obtain ⟨_, ⟨⟨c, rfl⟩, hc⟩, hcm⟩ := hw ▸ mem_range_self m
    have hcs : P.w c ∈ f.source := by
      rw [hf.source_eq]
      rintro (h | ⟨r, hr, h⟩)
      · exact hc h
      · obtain ⟨c', hc'⟩ := (hR r hr).2
        exact hwz c c' (h.symm.trans hc'.symm)
    have hcA : f (P.w c) ∉ f '' (φ.symm '' L ∪ U) := fun ⟨x, hx, he⟩ =>
      hCA c (hwA c) (f.injOn (hAs hx) hcs he ▸ hx)
    obtain ⟨r, hr, hyr⟩ := h4 y hy
    obtain ⟨a, ha⟩ := (hR r hr).1
    have := hf.apply_eq hε hε' hG hR hs hk hup (χ := fun c => χ (P.w c))
      (fun a b h => (h3 _ h).trans (hχ b)) a c
    refine of_decide_eq_true (hyr.trans ?_)
    rw [← ha, this, h2 _ hcs, hcm]
    exact decide_eq_true (mem_connectedComponentIn (hcm ▸ hcA))

end FurtherNotions.KnotFloer
