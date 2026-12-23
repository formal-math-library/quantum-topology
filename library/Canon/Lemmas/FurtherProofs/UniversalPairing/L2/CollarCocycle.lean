/-
Cocycles of a piece with collars that are coboundaries on the ends extend.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.CocycleGluing

/-!
# Cocycles of a piece with collars

Let `P` be a closed piece of a space `M` whose frontier consists of finitely many surfaces with
collars.  A cocycle of the fundamental group of `P` that is a coboundary on the loops of each of
these surfaces extends to a cocycle of the fundamental group of `M`.

## Main results

* `Canon.ProfiniteBoundary.IsCocycle.exists_extension_of_collars`
-/

open Set Function FundamentalGroup Topology unitInterval

namespace Canon.ProfiniteBoundary

variable {M ι T : Type} [TopologicalSpace M] [TopologicalSpace T] {P : Set M} {h : ι → T × ℝ → M}

/-- A concatenation is determined by the values of its parts. -/
private theorem trans_apply_congr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {r : A → B} {a b c : A} {a' b' c' : B} {p : Path a b} {q : Path b c} {p' : Path a' b'}
    {q' : Path b' c'} (hp : ∀ t, r (p t) = p' t) (hq : ∀ t, r (q t) = q' t) (t : I) :
    r (p.trans q t) = p'.trans q' t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- The map that pushes the outer halves of the collars to their ends. -/
private noncomputable def push (h : ι → T × ℝ → M) (s : I) (x : M) : M :=
  open Classical in if hx : ∃ q : ι × (T × ℝ), h q.1 q.2 = x then
    h hx.choose.1 (hx.choose.2.1, max hx.choose.2.2 ((1 - s) * hx.choose.2.2)) else x

section

variable (ho : ∀ j, IsOpenEmbedding (h j)) (hd : Pairwise fun i j => Disjoint (range (h i))
  (range (h j))) (hhP : ∀ j p, h j p ∈ P ↔ 0 ≤ p.2)

include ho hd in
private theorem push_apply (s : I) (j : ι) (p : T × ℝ) :
    push h s (h j p) = h j (p.1, max p.2 ((1 - s) * p.2)) := by
  have hx : ∃ q : ι × (T × ℝ), h q.1 q.2 = h j p := ⟨(j, p), rfl⟩
  rw [push, dif_pos hx]
  have hc := hx.choose_spec
  generalize hx.choose = q at hc ⊢
  obtain ⟨i, q⟩ := q
  obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hd hij) ⟨q, rfl⟩ ⟨p, hc.symm⟩
  rw [(ho i).injective hc]

include ho hd hhP in
private theorem push_eq_self {s : I} {x : M} (hx : x ∈ P) : push h s x = x := by
  by_cases h' : ∃ q : ι × (T × ℝ), h q.1 q.2 = x
  · obtain ⟨⟨j, p⟩, rfl⟩ := h'
    rw [push_apply ho hd, max_eq_left]
    have := (hhP j p).1 hx
    nlinarith [s.2.1]
  · rw [push, dif_neg h']

variable (hnh : ∀ x ∈ P, (∀ j, x ∉ range (h j)) → P ∈ 𝓝 x)

include ho hd hhP hnh in
private theorem continuousAt_push {x : M} (hx : x ∈ P ∪ ⋃ j, range (h j)) (s : I) :
    ContinuousAt (fun q : M × I => push h q.2 q.1) (x, s) := by
  by_cases h' : ∃ j, x ∈ range (h j)
  · obtain ⟨j, p, rfl⟩ := h'
    refine (((ho j).prodMap .id).continuousAt_iff (x := (p, s))).1 (Continuous.continuousAt ?_)
    have he : (fun q : M × I => push h q.2 q.1) ∘ Prod.map (h j) id =
        fun q => h j (q.1.1, max q.1.2 ((1 - q.2) * q.1.2)) :=
      funext fun q => push_apply ho hd q.2 j q.1
    rw [he]
    exact (ho j).continuous.comp (by fun_prop)
  · have hxP : x ∈ P := hx.resolve_right fun h1 => h' (mem_iUnion.1 h1)
    refine continuousAt_fst.congr ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (hnh x hxP fun j hj => h' ⟨j, hj⟩ : P ∈ 𝓝 (x, s).1)] with q hq
    exact (push_eq_self ho hd hhP hq).symm

include ho hnh in
private theorem isOpen_union_range : IsOpen (P ∪ ⋃ j, range (h j)) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  by_cases h' : ∃ j, x ∈ range (h j)
  · obtain ⟨j, hj⟩ := h'
    exact Filter.mem_of_superset ((ho j).isOpen_range.mem_nhds hj)
      ((subset_iUnion (fun j => range (h j)) j).trans subset_union_right)
  · exact Filter.mem_of_superset (hnh x (hx.resolve_right fun h1 => h' (mem_iUnion.1 h1))
      fun j hj => h' ⟨j, hj⟩) subset_union_left

include ho hd hhP hnh in
/-- **Cocycles of a piece with collars.** A cocycle of the piece that is a coboundary on the loops
of the ends of the collars extends. -/
theorem IsCocycle.exists_extension_of_collars [PathConnectedSpace T] [PathConnectedSpace P]
    (hP : IsClosed P) {G : Type} [Group G] {x₀ : P} {f : FundamentalGroup M x₀ →* G}
    {z : FundamentalGroup P x₀ → G → ℝ}
    (hz : IsCocycle (f.comp (map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) z) {k₀ : T}
    {e : ι → C(T, P)} (he : ∀ j k, (e j k : M) = h j (k, 0))
    (hz' : ∀ j, ∃ γ : Path (e j k₀) x₀,
      IsCoboundaryOn (f.comp (map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) z
        (range fun ℓ => fundamentalGroupMulEquivOfPath γ (map (e j) k₀ ℓ))) :
    ∃ z' : FundamentalGroup M x₀ → G → ℝ, IsCocycle f z' ∧
      (∀ c, z' (map ⟨Subtype.val, continuous_subtype_val⟩ x₀ c) = z c) ∧
      ∀ (y : ↥Pᶜ) (γ : Path (y : M) x₀), IsCoboundaryOn f z' (range fun ℓ =>
        fundamentalGroupMulEquivOfPath γ (map ⟨Subtype.val, continuous_subtype_val⟩ y ℓ)) := by
  obtain ⟨U, hUdef⟩ : ∃ U, U = P ∪ ⋃ j, range (h j) := ⟨_, rfl⟩
  have hU : IsOpen U := hUdef ▸ isOpen_union_range ho hnh
  have hPU : P ⊆ U := hUdef ▸ subset_union_left
  have hrange : ∀ j p, h j p ∈ U := fun j p => hUdef ▸ .inr (mem_iUnion.2 ⟨j, p, rfl⟩)
  have hUx : ∀ x ∈ U, x ∉ P → ∃ j p, h j p = x := fun x hx hxP =>
    mem_iUnion.1 ((hUdef ▸ hx : x ∈ P ∪ ⋃ j, range (h j)).resolve_left hxP)
  let ιP : C(P, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιU : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the retraction to the piece
  have hpush : ∀ x ∈ U, push h 1 x ∈ P := by
    intro x hx
    by_cases hxP : x ∈ P
    · rwa [push_eq_self ho hd hhP hxP]
    · obtain ⟨j, p, rfl⟩ := hUx x hx hxP
      rw [push_apply ho hd, hhP]
      simp
  have hpc : Continuous fun q : U × I => push h q.2 q.1 := continuous_iff_continuousAt.2 fun q =>
    (continuousAt_push ho hd hhP hnh (hUdef ▸ q.1.2) q.2).comp
      (f := fun q : U × I => ((q.1 : M), q.2)) (by fun_prop)
  let r : C(U, P) := ⟨fun u => ⟨push h 1 u, hpush u u.2⟩,
    (hpc.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let x₁ : U := ⟨x₀, hPU x₀.2⟩
  have hr : ∀ x (hx : x ∈ P), r ⟨x, hPU hx⟩ = ⟨x, hx⟩ := fun x hx =>
    Subtype.ext (push_eq_self ho hd hhP hx)
  have hzero : ∀ x, push h 0 x = x := fun x => by
    by_cases hx : ∃ q : ι × (T × ℝ), h q.1 q.2 = x
    · obtain ⟨⟨j, p⟩, rfl⟩ := hx
      simp [push_apply ho hd]
    · rw [push, dif_neg hx]
  have hret : ∀ c, map ιP x₀ (mapOfEq r (hr x₀ x₀.2) c) = map ιU x₁ c := fun c => by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    rw [mapOfEq_apply]
    refine (Quotient.sound (s := Path.Homotopic.setoid _ _) ⟨?_⟩).symm
    exact
      { toFun := fun a => push h a.1 (q a.2)
        continuous_toFun := hpc.comp (by fun_prop : Continuous fun a : I × I => (q a.2, a.1))
        map_zero_left := fun t => hzero _
        map_one_left := fun t => rfl
        prop' := fun s t ht => by
          rcases ht with rfl | rfl <;>
            simpa [ιU, x₁] using push_eq_self ho hd hhP x₀.2 }
  have hzU : IsCocycle (f.comp (map ιU x₁)) fun c => z (mapOfEq r (hr x₀ x₀.2) c) := by
    have h1 := hz.comp (mapOfEq r (hr x₀ x₀.2))
    rwa [show (f.comp (map ιP x₀)).comp (mapOfEq r (hr x₀ x₀.2)) = f.comp (map ιU x₁) from
      MonoidHom.ext fun c => congrArg f (hret c)] at h1
  let c : ∀ j, C(T × ℝ, U) := fun j =>
    ⟨fun p => ⟨h j p, hrange j p⟩, (ho j).continuous.subtype_mk _⟩
  let ιPU : C(P, U) := ⟨fun x => ⟨x, hPU x.2⟩, by fun_prop⟩
  have hUc : PathConnectedSpace U := by
    refine ⟨⟨x₁⟩, ?_⟩
    have hx : ∀ u, Joined x₁ u := by
      rintro ⟨x, hx⟩
      by_cases hxP : x ∈ P
      · exact (PathConnectedSpace.joined x₀ ⟨x, hxP⟩).map ιPU.continuous
      · obtain ⟨j, p, rfl⟩ := hUx x hx hxP
        have h1 := (PathConnectedSpace.joined x₀ (e j k₀)).map ιPU.continuous
        rw [show ιPU (e j k₀) = c j (k₀, 0) from Subtype.ext (he j k₀)] at h1
        exact h1.trans ((PathConnectedSpace.joined (k₀, (0 : ℝ)) p).map (c j).continuous)
    exact fun a b => (hx a).symm.trans (hx b)
  let j : C(↥(U ∩ Pᶜ), U) := ⟨fun w => ⟨w, w.2.1⟩, by fun_prop⟩
  obtain ⟨z', h1, h2, h5⟩ := hzU.exists_extension hU hP.isOpen_compl
    (eq_univ_of_forall fun x => (em (x ∈ P)).imp (fun hx => hPU hx) id) (j := j) (fun _ => rfl)
    fun x => by
      obtain ⟨i, p, hp⟩ := hUx x x.2.1 x.2.2
      obtain ⟨γ, hγ⟩ := hz' i
      have hneg : ∀ k (t : ℝ), t < 0 → h i (k, t) ∈ U ∩ Pᶜ := fun k t ht =>
        ⟨hrange i _, fun h1 => not_le.2 ht ((hhP i _).1 h1)⟩
      have hp0 : p.2 < 0 := not_le.1 fun h1 => x.2.2 (hp ▸ (hhP i p).2 h1)
      let b : ↥(U ∩ Pᶜ) := ⟨h i (k₀, -1), hneg k₀ (-1) (by norm_num)⟩
      refine ⟨b, ?_, ?_⟩
      · have hI : PathConnectedSpace (Iio (0 : ℝ)) :=
          isPathConnected_iff_pathConnectedSpace.1 ((convex_Iio 0).isPathConnected ⟨-1, by simp⟩)
        let w : C(T × Iio (0 : ℝ), ↥(U ∩ Pᶜ)) := ⟨fun q => ⟨h i (q.1, q.2), hneg _ _ q.2.2⟩,
          ((ho i).continuous.comp (by fun_prop)).subtype_mk _⟩
        have h1 := (PathConnectedSpace.joined (k₀, (⟨-1, by simp⟩ : Iio (0 : ℝ)))
          (p.1, ⟨p.2, hp0⟩)).map w.continuous
        rwa [show w (p.1, ⟨p.2, hp0⟩) = x from Subtype.ext hp] at h1
      -- the retraction carries the loops near the end of the collar to loops of the end
      · let δ : Path (-1 : ℝ) 0 := ⟨⟨fun t => t - 1, by fun_prop⟩, by simp, by simp⟩
        let γ' : Path (j b) x₁ := (((Path.refl k₀).prod δ).map (c i).continuous).trans
          ((γ.map ιPU.continuous).cast (Subtype.ext (he i k₀)).symm rfl)
        have hri : ∀ k (t : ℝ), t ≤ 0 → r (c i (k, t)) = e i k := fun k t ht => by
          refine Subtype.ext ((push_apply ho hd 1 i (k, t)).trans ?_)
          rw [he]
          simp [ht]
        have hγ' : ∀ t, r (γ' t) = (Path.refl (e i k₀)).trans γ t :=
          trans_apply_congr (fun t => hri k₀ (t - 1) (by linarith [t.2.2])) fun t => hr _ (γ t).2
        have hsymm : ∀ t, r (γ'.symm t) = ((Path.refl (e i k₀)).trans γ).symm t := fun t => hγ' _
        obtain ⟨u, hu⟩ := hγ
        refine ⟨γ', u, ?_⟩
        rintro _ ⟨ℓ, rfl⟩ y
        obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective ℓ
        -- the loop stays in the collar
        have hq : ∀ t, (q t : M) ∈ range (h i) := by
          have hopen : ∀ i', IsOpen {t : I | (q t : M) ∈ range (h i')} := fun i' =>
            (ho i').isOpen_range.preimage (by fun_prop)
          have hcl : IsClosed {t : I | (q t : M) ∈ range (h i)} := by
            refine isOpen_compl_iff.1 ?_
            rw [show {t : I | (q t : M) ∈ range (h i)}ᶜ =
              ⋃ (i' : ι) (_ : i' ≠ i), {t : I | (q t : M) ∈ range (h i')} from ?_]
            · exact isOpen_iUnion fun i' => isOpen_iUnion fun _ => hopen i'
            · ext t
              simp only [mem_iUnion, exists_prop]
              refine ⟨fun ht => ?_, fun ⟨i', hi', ht'⟩ ht => disjoint_left.1 (hd hi') ht' ht⟩
              obtain ⟨i', p', hp'⟩ := hUx _ (q t).2.1 (q t).2.2
              exact ⟨i', fun hi' => ht (hi' ▸ ⟨p', hp'⟩), p', hp'⟩
          have h1 := IsClopen.eq_univ ⟨hcl, hopen i⟩ ⟨0, by
            rw [mem_ofPred_eq, q.source]
            exact ⟨_, rfl⟩⟩
          exact fun t => h1.superset (mem_univ t)
        let hom := (ho i).isEmbedding.toHomeomorph
        have hqt : ∀ t, h i (hom.symm ⟨q t, hq t⟩) = q t := fun t =>
          congrArg Subtype.val (hom.apply_symm_apply ⟨q t, hq t⟩)
        have hqb : ∀ t, q t = b → (hom.symm ⟨q t, hq t⟩).1 = k₀ := fun t ht =>
          congrArg Prod.fst ((ho i).injective ((hqt t).trans (congrArg Subtype.val ht)))
        let q' : Path k₀ k₀ := ⟨⟨fun t => (hom.symm ⟨q t, hq t⟩).1, by fun_prop⟩,
          hqb 0 q.source, hqb 1 q.target⟩
        have hrq : ∀ t, r ((q.map j.continuous) t) = (q'.map (e i).continuous) t := fun t => by
          have h1 : j (q t) = c i (hom.symm ⟨q t, hq t⟩) := Subtype.ext (hqt t).symm
          refine (congrArg r h1).trans (hri _ _ (not_lt.1 fun h2 => (q t).2.2 ?_))
          rw [← hqt]
          exact (hhP i _).2 h2.le
        have key : mapOfEq r (hr x₀ x₀.2) (fundamentalGroupMulEquivOfPath γ' (map j b
            (Path.Homotopic.Quotient.mk q))) = fundamentalGroupMulEquivOfPath γ
              (map (e i) k₀ (Path.Homotopic.Quotient.mk q')) := by
          have h1 : fundamentalGroupMulEquivOfPath γ =
              fundamentalGroupMulEquivOfPath ((Path.refl (e i k₀)).trans γ) := by
            have h2 : Path.Homotopic.Quotient.mk γ =
              Path.Homotopic.Quotient.mk ((Path.refl (e i k₀)).trans γ) :=
                Quotient.sound ⟨(Path.Homotopy.reflTrans γ).symm⟩
            unfold fundamentalGroupMulEquivOfPath
            exact congrArg (fun a => ((CategoryTheory.Groupoid.isoEquivHom
              (FundamentalGroupoid.mk (e i k₀)) (FundamentalGroupoid.mk x₀)).symm a).conj) h2
          rw [h1, mapOfEq_apply]
          exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
            trans_apply_congr hsymm (trans_apply_congr hrq hγ') t))
        have h1 := hu _ ⟨_, key.symm⟩ y
        rwa [MonoidHom.comp_apply, hret] at h1
  refine ⟨z', h1, fun c => (?_ : z' (map ιP x₀ c) = z c), h5⟩
  have h3 := h2 (map ιPU x₀ c)
  have h4 : mapOfEq r (hr x₀ x₀.2) (map ιPU x₀ c) = c := by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    rw [mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hr (q t) (q t).2))
  rw [h4] at h3
  rw [← h3]
  congr 1
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  rfl

end

end Canon.ProfiniteBoundary
