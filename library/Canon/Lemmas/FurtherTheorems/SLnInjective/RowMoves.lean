/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EndRows
import Canon.Lemmas.SLnSkein.Deformation
import Canon.Lemmas.SLnSkein.Stacking
import Canon.Lemmas.Skein.SLnTriangle.DeformationEnds

/-!
# Rows of isotopic webs and of products

An isotopy moves the ends of a web along their walls, without a change of their order, and it moves
the web with any states at these ends.  So the products of the classes in two rows, one web above
the other, form a row.

## Main definitions

* `FurtherTheorems.SLnInjective.HasSameRows d W W'`: the ends of two webs correspond.

## Main results

* `FurtherTheorems.SLnInjective.HasEnds.exists_of_isotopic`: the ends move along an isotopy.
* `FurtherTheorems.SLnInjective.IsRow.mul`: the products of two rows.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {ι κ : Type*} {W W' : FramedWeb (𝓡∂ 2) S n}
  {p : ι → S × ℝ} {d : ι → Bool}

/-- The ends of a web, in any parametrisation of its circles and edges. -/
theorem HasEnds.exists_param [T2Space S] (h : HasEnds W p d)
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hp : IsWebParam n c e)
    (hf : W.frames = webFrames c e) : ∃ x : ι → Fin nE × Bool, Function.Injective x ∧
      range x = {y | (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S} ∧
      ∀ i, (endFrame e (x i)).proj = p i ∧ d i = !(x i).2 := by
  obtain ⟨nC', nE', c', e', s', x', hp', hf', -, -, hx', hr', he'⟩ := h
  have hb : ∀ i, (endFrame e' (x' i)).proj.1 ∈ (𝓡∂ 2).boundary S :=
    fun i => hr'.subset (mem_range_self i)
  choose x hx using fun i => SLnTriangle.exists_endFrame_eq hp' hp (hf'.symm.trans hf) (hb i)
  refine ⟨x, fun i j hij => hx' (hp'.eq_of_boundary (hb j) ?_), Set.ext fun y => ⟨?_, fun hy => ?_⟩,
    fun i => ⟨(hx i).1.trans (he' i).1, (he' i).2.trans (congrArg (!·) (hx i).2.symm)⟩⟩
  · rw [← (hx i).1, hij, (hx j).1]
  · rintro ⟨i, rfl⟩
    exact (congrArg Prod.fst (hx i).1 ▸ hb i : (endFrame e (x i)).proj.1 ∈ (𝓡∂ 2).boundary S)
  · obtain ⟨y', hy', -⟩ := SLnTriangle.exists_endFrame_eq hp hp' (hf.symm.trans hf') hy
    have hb' : (endFrame e' y').proj.1 ∈ (𝓡∂ 2).boundary S := by
      rw [hy']
      exact hy
    obtain ⟨i, rfl⟩ := hr'.superset hb'
    exact ⟨i, hp.eq_of_boundary hy ((hx i).1.trans hy')⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The ends with given states, in any parametrisation of the edges. -/
theorem setOf_state_eq_webStates {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {x : ι → Fin nE × Bool} (hr : range x = {y | (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S})
    (he : ∀ i, (endFrame e (x i)).proj = p i) {s : ι → Fin n} {t : Fin nE → Bool → Fin n}
    (ht : ∀ i, t (x i).1 (x i).2 = s i) (k : Fin n) :
    {q | ∃ i, s i = k ∧ p i = q} = webStates e t k := by
  ext q
  constructor
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨he i ▸ hr.subset (mem_range_self i), x i, he i, ht i⟩
  · rintro ⟨hq, y, rfl, rfl⟩
    obtain ⟨i, rfl⟩ := hr.superset hq
    exact ⟨i, (ht i).symm, (he i).symm⟩

/-- States at given ends of edges. -/
theorem exists_states {x : ι → Fin nE × Bool} (hx : Function.Injective x)
    (s₀ : Fin nE → Bool → Fin n) (s : ι → Fin n) :
    ∃ t : Fin nE → Bool → Fin n, ∀ i, t (x i).1 (x i).2 = s i := by
  classical
  refine ⟨fun j b => if h : ∃ i, x i = (j, b) then s h.choose else s₀ j b, fun i => ?_⟩
  have h : ∃ i', x i' = ((x i).1, (x i).2) := ⟨i, rfl⟩
  exact (dif_pos h).trans (congrArg s (hx h.choose_spec))

section family

variable [T2Space S] {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The ends of a family of webs stay on their walls and keep their order. -/
theorem isOrdered_iff_of_family (hn : 2 ≤ n)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (hx : ∀ x, Continuous fun u => (endFrame (e u) x).proj) {x : ι → Fin nE × Bool}
    (hi : Function.Injective x)
    (hb : ∀ i, (endFrame (e 0) (x i)).proj.1 ∈ (𝓡∂ 2).boundary S) (w : ι → Set S) (r : ι → ℝ) :
    IsOrdered (fun i => (endFrame (e 0) (x i)).proj) w r ↔
      IsOrdered (fun i => (endFrame (e 1) (x i)).proj) w r := by
  have hB : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, (endFrame (e u) (x i)).proj.1 ∈ (𝓡∂ 2).boundary S :=
    fun i u hu => (SLnTriangle.mem_boundary_iff_of_family hn hp hx (x i) hu).2 (hb i)
  have hw : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame (e u) (x i)).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame (e 0) (x i)).proj.1 := fun i u hu =>
    (connectedComponentIn_eq ((isPreconnected_Icc.image _
      (continuous_fst.comp (hx (x i))).continuousOn).subset_connectedComponentIn
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hB i v hv)
        ⟨u, hu, rfl⟩)).symm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hA : (∀ i, connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame (e 0) (x i)).proj.1 = w i) ↔
      ∀ i, connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame (e 1) (x i)).proj.1 = w i :=
    forall_congr' fun i => by rw [hw i 1 h1]
  have key : ∀ i j, connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame (e 0) (x i)).proj.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame (e 0) (x j)).proj.1 →
      ((endFrame (e 1) (x i)).proj.2 < (endFrame (e 1) (x j)).proj.2 ↔
        (endFrame (e 0) (x i)).proj.2 < (endFrame (e 0) (x j)).proj.2) := by
    intro i j hij
    rcases eq_or_ne i j with rfl | hne
    · simp
    have h2 := SLnTriangle.neg_iff_of_ne_zero
      (f := fun u => (endFrame (e u) (x i)).proj.2 - (endFrame (e u) (x j)).proj.2)
      ((continuous_snd.comp (hx (x i))).sub (continuous_snd.comp (hx (x j)))) (fun u hu h => ?_) h1
    · simpa only [sub_neg] using h2
    · exact hne (hi ((hp u hu).2.2.2.2.2.2.1 _ _ (hB i u hu) (hB j u hu)
        (by rw [hw i u hu, hw j u hu, hij]) (sub_eq_zero.1 h)))
  exact ⟨fun h => ⟨hA.1 h.1, fun i j hij => (key i j (by rw [h.1, h.1, hij])).trans (h.2 i j hij)⟩,
    fun h => ⟨hA.2 h.1, fun i j hij =>
      (key i j (by rw [hA.2 h.1, hA.2 h.1, hij])).symm.trans (h.2 i j hij)⟩⟩

end family

variable (d) in
/-- The ends of `W` correspond to those of `W'`, in the same order on the same walls, and the webs
with the same states at the ends are isotopic. -/
def HasSameRows (W W' : FramedWeb (𝓡∂ 2) S n) : Prop :=
  ∀ (p : ι → S × ℝ) (h : HasEnds W p d), ∃ (p' : ι → S × ℝ) (h' : HasEnds W' p' d),
    (∀ (w : ι → Set S) (r : ι → ℝ), IsOrdered p w r → IsOrdered p' w r) ∧
      ∀ s, (h.restate s).Isotopic (h'.restate s)

/-- One step of an isotopy moves the ends, in both directions. -/
theorem hasSameRows_of_deformation [T2Space S] (hn : 2 ≤ n) (hW : W.Deformation W') :
    HasSameRows d W W' ∧ HasSameRows d W' W := by
  obtain ⟨nC, nE, c, e, s₀, hc, he, hp, hf₀, hv₀, hs₀, hf₁, hv₁, hs₁⟩ := hW
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hx : ∀ x, Continuous fun u => (endFrame (e u) x).proj :=
    SLnTriangle.continuous_endFrame_family fun j => (he j).1
  have hb : {y | (endFrame (e 1) y).proj.1 ∈ (𝓡∂ 2).boundary S} =
      {y | (endFrame (e 0) y).proj.1 ∈ (𝓡∂ 2).boundary S} :=
    Set.ext fun y => SLnTriangle.mem_boundary_iff_of_family hn hp hx y h1
  have key : ∀ (x : ι → Fin nE × Bool), Function.Injective x →
      range x = {y | (endFrame (e 0) y).proj.1 ∈ (𝓡∂ 2).boundary S} →
      ∀ (h : HasEnds W (fun i => (endFrame (e 0) (x i)).proj) d)
        (h' : HasEnds W' (fun i => (endFrame (e 1) (x i)).proj) d) (s : ι → Fin n),
        (h.restate s).Deformation (h'.restate s) := by
    intro x hi hr h h' s
    obtain ⟨t, ht⟩ := exists_states hi s₀ s
    exact ⟨nC, nE, c, e, t, hc, he, hp, hf₀, hv₀,
      funext fun k => setOf_state_eq_webStates hr (fun _ => rfl) ht k, hf₁, hv₁,
      funext fun k => setOf_state_eq_webStates (hr.trans hb.symm) (fun _ => rfl) ht k⟩
  constructor
  · intro p h
    obtain ⟨x, hi, hr, h2⟩ := h.exists_param (hp 0 h0) hf₀
    obtain rfl : (fun i => (endFrame (e 0) (x i)).proj) = p := funext fun i => (h2 i).1
    exact ⟨_, ⟨nC, nE, c 1, e 1, s₀, x, hp 1 h1, hf₁, hv₁, hs₁, hi, hr.trans hb.symm,
      fun i => ⟨rfl, (h2 i).2⟩⟩, fun w r =>
        (isOrdered_iff_of_family hn hp hx hi (fun i => hr.subset (mem_range_self i)) w r).1,
      fun s => .rel _ _ (key x hi hr _ _ s)⟩
  · intro p h
    obtain ⟨x, hi, hr, h2⟩ := h.exists_param (hp 1 h1) hf₁
    obtain rfl : (fun i => (endFrame (e 1) (x i)).proj) = p := funext fun i => (h2 i).1
    rw [hb] at hr
    exact ⟨_, ⟨nC, nE, c 0, e 0, s₀, x, hp 0 h0, hf₀, hv₀, hs₀, hi, hr,
      fun i => ⟨rfl, (h2 i).2⟩⟩, fun w r =>
        (isOrdered_iff_of_family hn hp hx hi (fun i => hr.subset (mem_range_self i)) w r).2,
      fun s => .symm _ _ (.rel _ _ (key x hi hr _ _ s))⟩

/-- The ends correspond in two steps. -/
theorem HasSameRows.trans {W'' : FramedWeb (𝓡∂ 2) S n} (h : HasSameRows d W W')
    (h' : HasSameRows d W' W'') : HasSameRows d W W'' := fun p hp => by
  obtain ⟨p₁, h₁, h2, h3⟩ := h p hp
  obtain ⟨p₂, h₂, h4, h5⟩ := h' p₁ h₁
  exact ⟨p₂, h₂, fun w r hw => h4 w r (h2 w r hw), fun s => .trans _ _ _ (h3 s) (h5 s)⟩

/-- **The ends of a web move along an isotopy**, in their order on each wall, and the web with any
states at these ends moves with them. -/
theorem HasEnds.exists_of_isotopic [T2Space S] (hn : 2 ≤ n) (h : HasEnds W p d)
    (hW : W.Isotopic W') : ∃ (p' : ι → S × ℝ) (h' : HasEnds W' p' d),
      (∀ (w : ι → Set S) (r : ι → ℝ), IsOrdered p w r → IsOrdered p' w r) ∧
        ∀ s, (h.restate s).Isotopic (h'.restate s) := by
  suffices key : HasSameRows d W W' ∧ HasSameRows d W' W from key.1 p h
  clear h
  induction hW with
  | rel _ _ h => exact hasSameRows_of_deformation hn h
  | refl _ => exact ⟨fun p h => ⟨p, h, fun _ _ => id, fun s => .refl _⟩,
      fun p h => ⟨p, h, fun _ _ => id, fun s => .refl _⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points of the circles and edges are points of the web. -/
theorem mem_fst_image_webFrames
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    (∀ i t, (c i t).proj ∈ Sigma.fst '' webFrames c e) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ Sigma.fst '' webFrames c e :=
  ⟨fun i t => ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩,
    fun j t ht => ⟨_, Or.inr (mem_iUnion.2 ⟨j, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩⟩

/-- The ends of a web are points of it. -/
theorem HasEnds.mem_carrier (h : HasEnds W p d) (i : ι) : p i ∈ W.carrier := by
  obtain ⟨nC, nE, c, e, s, x, -, hf, -, -, -, -, he⟩ := h
  rw [FramedWeb.carrier, hf, ← (he i).1]
  exact (mem_fst_image_webFrames c e).2 _ _ (endTime_mem_Icc _)

/-- A web above another one has the ends of both. -/
theorem HasEnds.exists_union {p' : κ → S × ℝ} {d' : κ → Bool} (h : HasEnds W p d)
    (h' : HasEnds W' p' d') (hW : ∀ z ∈ W.carrier, 0 < z.2) (hW' : ∀ z ∈ W'.carrier, z.2 < 0) :
    ∃ U : FramedWeb (𝓡∂ 2) S n, HasEnds U (Sum.elim p p') (Sum.elim d d') ∧
      U.frames = W.frames ∪ W'.frames ∧ U.vertices = W.vertices ∪ W'.vertices := by
  obtain ⟨nC, nE, c, e, s, x, hp, hf, hv, hs, hx, hr, he⟩ := h
  obtain ⟨nC', nE', c', e', s', x', hp', hf', hv', hs', hx', hr', he'⟩ := h'
  rw [FramedWeb.carrier, hf] at hW
  rw [FramedWeb.carrier, hf'] at hW'
  have hc := mem_fst_image_webFrames c e
  have hc' := mem_fst_image_webFrames c' e'
  have hw := hp.append hp' (fun i t => hW _ (hc.1 i t)) (fun j t ht => hW _ (hc.2 j t ht))
    (fun i t => hW' _ (hc'.1 i t)) (fun j t ht => hW' _ (hc'.2 j t ht))
  have hl : ∀ i b, endFrame (Fin.append e e') (Fin.castAdd nE' i, b) = endFrame e (i, b) :=
    fun i b => congrFun (Fin.append_left e e' i) _
  have hr₂ : ∀ i b, endFrame (Fin.append e e') (Fin.natAdd nE i, b) = endFrame e' (i, b) :=
    fun i b => congrFun (Fin.append_right e e' i) _
  have hl₂ : ∀ i b, (endFrame (Fin.append e e') (Fin.castAdd nE' i, b)).proj.1 ∈
      (𝓡∂ 2).boundary S ↔ (endFrame e (i, b)).proj.1 ∈ (𝓡∂ 2).boundary S := fun i b => by rw [hl]
  have hr₃ : ∀ i b, (endFrame (Fin.append e e') (Fin.natAdd nE i, b)).proj.1 ∈
      (𝓡∂ 2).boundary S ↔ (endFrame e' (i, b)).proj.1 ∈ (𝓡∂ 2).boundary S := fun i b => by rw [hr₂]
  refine ⟨⟨_, _, _, _, _, _, _, Fin.append s s', hw, rfl, rfl, rfl⟩,
    ⟨_, _, _, _, Fin.append s s', Sum.elim (fun i => (Fin.castAdd nE' (x i).1, (x i).2))
      (fun i => (Fin.natAdd nE (x' i).1, (x' i).2)), hw, rfl, rfl, rfl, ?_, ?_, ?_⟩,
    by simp [webFrames_append, hf, hf'], by simp [webVertices_append, hv, hv']⟩
  · refine Function.Injective.sumElim (fun i j h => hx ?_) (fun i j h => hx' ?_) fun i j h => ?_
    · exact Prod.ext (Fin.castAdd_injective _ _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · exact Prod.ext (Fin.natAdd_injective _ _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · have h2 := congrArg Fin.val (Prod.mk.inj h).1
      rw [Fin.val_castAdd, Fin.val_natAdd] at h2
      omega
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨i | i, rfl⟩
      · exact (hl₂ _ _).2 (hr.subset (mem_range_self i))
      · exact (hr₃ _ _).2 (hr'.subset (mem_range_self i))
    · rintro ⟨j, b⟩
      refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
      · obtain ⟨i, hi⟩ := hr.superset ((hl₂ j b).1 hj)
        exact ⟨.inl i, by simp [hi]⟩
      · obtain ⟨i, hi⟩ := hr'.superset ((hr₃ j b).1 hj)
        exact ⟨.inr i, by simp [hi]⟩
  · rintro (i | i)
    · exact ⟨(congrArg _ (hl _ _)).trans (he i).1, (he i).2⟩
    · exact ⟨(congrArg _ (hr₂ _ _)).trans (he' i).1, (he' i).2⟩

variable {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {v : Rˣ}
  {w : ι → Set S} {r : ι → ℝ} {F : (ι → Fin n) → StatedSLnSkein n o R v} {d' : κ → Bool}
  {w' : κ → Set S} {r' : κ → ℝ} {G : (κ → Fin n) → StatedSLnSkein n o R v}

/-- **The products of two rows form a row**, with the ends of the first row above. -/
theorem IsRow.mul [T2Space S] (hn : 2 ≤ n) (hF : IsRow o v d w r F) (hG : IsRow o v d' w' r' G)
    (h : ∀ i j, r' j < r i) : IsRow o v (Sum.elim d d') (Sum.elim w w') (Sum.elim r r')
      fun s => F (s ∘ Sum.inl) * G (s ∘ Sum.inr) := by
  obtain ⟨W₁, p₁, h₁, ho₁, hF⟩ := hF
  obtain ⟨W₂, p₂, h₂, ho₂, hG⟩ := hG
  obtain ⟨V, ⟨U₁, U₂, hU₁, hU₂, hpos, hneg, -⟩, -⟩ := FramedWeb.exists_isStack W₁ W₂
  obtain ⟨q₁, k₁, hk₁, hi₁⟩ := h₁.exists_of_isotopic hn hU₁
  obtain ⟨q₂, k₂, hk₂, hi₂⟩ := h₂.exists_of_isotopic hn hU₂
  obtain ⟨U, hU, hf, hv⟩ := k₁.exists_union k₂ hpos hneg
  have hq₁ : ∀ i, 0 < (q₁ i).2 := fun i => hpos _ (k₁.mem_carrier i)
  have hq₂ : ∀ i, (q₂ i).2 < 0 := fun i => hneg _ (k₂.mem_carrier i)
  refine ⟨U, _, hU, ⟨?_, ?_⟩, fun s => ?_⟩
  · rintro (i | i)
    · exact (hk₁ w r ho₁).1 i
    · exact (hk₂ w' r' ho₂).1 i
  · rintro (i | i) (j | j) hij
    · exact (hk₁ w r ho₁).2 i j hij
    · exact iff_of_false (lt_asymm ((hq₂ j).trans (hq₁ i))) (lt_asymm (h i j))
    · exact iff_of_true ((hq₂ i).trans (hq₁ j)) (h j i)
    · exact (hk₂ w' r' ho₂).2 i j hij
  · have hst : FramedWeb.IsStack (h₁.restate (s ∘ Sum.inl)) (h₂.restate (s ∘ Sum.inr))
        (hU.restate s) := by
      refine ⟨k₁.restate _, k₂.restate _, hi₁ _, hi₂ _, hpos, hneg, hf, hv, fun k => ?_⟩
      ext z
      constructor
      · rintro ⟨i | i, rfl, rfl⟩
        · exact Or.inl ⟨i, rfl, rfl⟩
        · exact Or.inr ⟨i, rfl, rfl⟩
      · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact ⟨.inl i, rfl, rfl⟩
        · exact ⟨.inr i, rfl, rfl⟩
    refine (congrArg₂ (· * ·) (hF _) (hG _)).trans ?_
    exact (map_mul _ _ _).symm.trans
      (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr ⟨_, _, _, hst, rfl, rfl⟩))))

end FurtherTheorems.SLnInjective
