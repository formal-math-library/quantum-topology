import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedBlobs

/-!
# Squeezing combinations of fields

Squeezing fields on a blob `b` takes combinations that are null at a blob `q` to combinations that
are null at the pushed blob, if `q` lies inside `b`, and at `q` itself, if `q` contains `b` or lies
outside.  The difference of a field and the squeezed one is null at `b`.

## Main results

* `FurtherProofs.BlobGluing.single_sub_single_mem_null`
* `FurtherProofs.BlobGluing.mapDomain_mem_null_of_isMoved`,
  `FurtherProofs.BlobGluing.mapDomain_mem_null_of_lt`,
  `FurtherProofs.BlobGluing.mapDomain_mem_null_of_disjoint`
-/

open Set PLBlob PLTopology Function Finsupp

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {X : Manifold (n + 1)} {γ : Type*} [LinearOrder γ] {ν : γ ≃ Blob X}

theorem isCut_singleton {q : γ} {x : S.Field X} :
    (blobCuts U ν).IsCut {q} x ↔ S.IsCut {ν q} x :=
  iff_of_eq (congrArg (S.IsCut · x) (Finset.map_singleton _ _))

/-- Maps of fields that respect the restriction to a blob and the relation of agreeing outside of it
respect nullness. -/
theorem mapDomain_mem_null_of_homeo {X' : Manifold (n + 1)} {γ' : Type*} [LinearOrder γ']
    {ν' : γ' ≃ Blob X'} {q : γ} {q' : γ'} (e : (ν q).ball.Homeo (ν' q').ball)
    {g : S.Field X → S.Field X'} {u : S.Field X →₀ K} (hcut : ∀ x ∈ u.support, S.IsCut {ν q} x)
    (hcut' : ∀ x ∈ u.support, S.IsCut {ν' q'} (g x))
    (hres : ∀ x ∈ u.support, S.restrict (ν' q') (g x) = S.map e (S.restrict (ν q) x))
    (hout : ∀ x ∈ u.support, ∀ y ∈ u.support,
      outsidePart (S := S) (ν' q') (g x) = outsidePart (ν' q') (g y) ↔
        outsidePart (S := S) (ν q) x = outsidePart (ν q) y)
    (h : u ∈ (blobCuts U ν).null q) : u.mapDomain g ∈ (blobCuts U ν').null q' := by
  classical
  have hsupp : ∀ y ∈ (u.mapDomain g).support, ∃ x ∈ u.support, g x = y := fun y hy =>
    Finset.mem_image.1 (mapDomain_support hy)
  rw [Cuts.mem_null_iff_support fun x hx => (isCut_singleton U).2 (hcut x hx)] at h
  refine (Cuts.mem_null_iff_support fun y hy => ?_).2 fun y hy => ?_
  · obtain ⟨x, hx, rfl⟩ := hsupp y hy
    exact (isCut_singleton U).2 (hcut' x hx)
  obtain ⟨x, hx, rfl⟩ := hsupp y hy
  change innerPart (S.restrict (ν' q')) (outsidePart (ν' q')) (outsidePart (ν' q') (g x)) _ ∈
    U.rel _ _ (S.bd (S.restrict (ν' q') (g x)))
  rw [hres x hx, S.bd_map, ← U.map_rel (ν q).isBall_ball]
  refine ⟨_, h x hx, (mapDomain_innerPart fun y hy _ => (hres y hy).symm).trans ?_⟩
  rw [innerPart, innerPart, linearCombination_mapDomain, linearCombination_apply,
    linearCombination_apply]
  refine Finsupp.sum_congr fun y hy => congrArg (u y • ·) ?_
  by_cases hyx : (blobCuts U ν).out q y = (blobCuts U ν).out q x
  · rw [if_pos hyx, comp_apply, if_pos ((hout y hy x hx).2 hyx)]
  · rw [if_neg hyx, comp_apply, if_neg fun h => hyx ((hout y hy x hx).1 h)]

/-- **Squeezed combinations.** If a combination of fields is null at a blob `q` inside `b`, then the
combination of the squeezed fields is null at the pushed blob. -/
theorem mapDomain_mem_null_of_isMoved {Q : Finset (Blob X)} {b : Blob X} {q q' : γ} (hb : b ∈ Q)
    (hq : ν q ∈ Q) {H : HalfBicollar b.ball} (hqq : IsMoved b.map H.push (ν q) (ν q'))
    {g : S.Field X → S.Field X} {u : S.Field X →₀ K}
    (hu : ∀ x ∈ u.support, S.IsCut Q x ∧ S.IsSqueezedOn b.map H x (g x))
    (h : u ∈ (blobCuts U ν).null q) : u.mapDomain g ∈ (blobCuts U ν).null q' := by
  classical
  obtain ⟨t, e, ht, htq, hq'⟩ := id hqq
  have hcut : ∀ x ∈ u.support, S.IsCut {ν q} x := fun x hx =>
    (hu x hx).1.mono (Finset.singleton_subset_iff.2 hq)
  have hcut' : ∀ x ∈ u.support, S.IsCut {ν q'} (g x) := fun x hx =>
    (hu x hx).1.squeeze hb (hu x hx).2 fun p hp =>
      .inr ⟨ν q, hq, Finset.mem_singleton.1 hp ▸ hqq⟩
  have hres : ∀ x ∈ u.support, S.restrict (ν q') (g x) = S.map e.symm (S.restrict (ν q) x) :=
    fun x hx =>
      SystemOfFields.restrict_eq ((hu x hx).2.restricts ht.isPL htq hq' ((hu x hx).1.restricts hq))
  have hout : ∀ x ∈ u.support, ∀ y ∈ u.support,
      outsidePart (S := S) (ν q') (g x) = outsidePart (ν q') (g y) ↔
        outsidePart (S := S) (ν q) x = outsidePart (ν q) y := fun x hx y hy => by
    rw [outside_eq_iff (hcut' x hx) (Finset.mem_singleton_self _),
      outside_eq_iff (hcut x hx) (Finset.mem_singleton_self _)]
    obtain ⟨hx1, hx2⟩ := hu x hx
    obtain ⟨hy1, hy2⟩ := hu y hy
    exact ⟨fun h => h.of_squeeze hx1 hy1 hb hq hx2 hy2 hqq,
      fun h => h.squeeze hx1 hb hq hx2 hy2 hqq⟩
  exact mapDomain_mem_null_of_homeo U e.symm hcut hcut' hres hout h

/-- The difference of a field and the field squeezed on a blob is null at this blob. -/
theorem single_sub_single_mem_null {b : γ} {H : HalfBicollar (ν b).ball} {x x' : S.Field X}
    (hx : S.IsCut {ν b} x) (h : S.IsSqueezedOn (ν b).map H x x') :
    single x 1 - single x' (1 : K) ∈ (blobCuts U ν).null b := by
  have hout : (blobCuts U ν).out b x' = (blobCuts U ν).out b x := Quot.sound h.1.symm
  intro y hy
  rw [map_sub, innerPart, linearCombination_single, linearCombination_single, one_smul, one_smul,
    hout]
  split_ifs with hyx
  · obtain ⟨-, d, d', hd, hd', hdd⟩ := h
    rw [show (blobCuts U ν).res b x = d from SystemOfFields.restrict_eq hd,
      show (blobCuts U ν).res b x' = d' from SystemOfFields.restrict_eq hd',
      ← (blobCuts U ν).bd_eq ((isCut_singleton U).2 hx) ((isCut_singleton U).2 hy) hyx,
      show (blobCuts U ν).res b x = d from SystemOfFields.restrict_eq hd]
    exact hdd.sub_mem U _
  · rw [sub_zero]
    exact zero_mem _

variable {b : γ} {H : HalfBicollar (ν b).ball} {g : S.Field X → S.Field X} {u : S.Field X →₀ K}

theorem isCut_of_isSqueezedOn {Q : Finset γ} {x x' : S.Field X} (hb : b ∈ Q)
    (hx : (blobCuts U ν).IsCut Q x) (h : S.IsSqueezedOn (ν b).map H x x')
    (hQ : ∀ q ∈ Q, ¬ν q < ν b) : (blobCuts U ν).IsCut Q x' :=
  SystemOfFields.IsCut.squeeze hx (mem_map_names hb) h fun q hq => by
    obtain ⟨q, hq', rfl⟩ := Finset.mem_map.1 hq
    exact .inl ⟨hq, hQ q hq'⟩

/-- Squeezing on a blob inside `r` does not change whether a combination is null at `r`. -/
theorem mapDomain_mem_null_of_lt {r : γ} (hbr : ν b < ν r)
    (hu : ∀ x ∈ u.support, (blobCuts U ν).IsCut {b, r} x ∧ S.IsSqueezedOn (ν b).map H x (g x))
    (h : u ∈ (blobCuts U ν).null r) : u.mapDomain g ∈ (blobCuts U ν).null r := by
  classical
  have hsum : u - u.mapDomain g = ∑ x ∈ u.support, u x • (single x 1 - single (g x) (1 : K)) := by
    simp only [smul_sub, smul_single_one, Finset.sum_sub_distrib]
    exact congrArg (· - u.mapDomain g) u.sum_single.symm
  rw [← sub_sub_cancel u (u.mapDomain g), hsum]
  refine sub_mem h (Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_)
  obtain ⟨hx, hsq⟩ := hu x hx
  have hx₁ := (blobCuts U ν).isCut_mono (by simp : {b} ⊆ ({b, r} : Finset γ)) hx
  refine Cuts.null_le_null (C := blobCuts U ν) hbr (fun y hy => ?_)
    (single_sub_single_mem_null U ((isCut_singleton U).1 hx₁) hsq)
  rcases Finset.mem_union.1 (Finsupp.support_sub hy) with hy | hy
  · rwa [Finset.mem_singleton.1 (support_single_subset hy)]
  · rw [Finset.mem_singleton.1 (support_single_subset hy)]
    refine isCut_of_isSqueezedOn U (by simp) hx hsq fun q hq => ?_
    rcases Finset.mem_insert.1 hq with rfl | hq
    exacts [lt_irrefl _, Finset.mem_singleton.1 hq ▸ hbr.not_gt]

/-- Squeezing on a blob outside `q` does not change whether a combination is null at `q`. -/
theorem mapDomain_mem_null_of_disjoint {q : γ} (hbq : ¬ν b < ν q) (hqb : ¬ν q < ν b) (hne : b ≠ q)
    (hu : ∀ x ∈ u.support, (blobCuts U ν).IsCut {b, q} x ∧ S.IsSqueezedOn (ν b).map H x (g x))
    (h : u ∈ (blobCuts U ν).null q) : u.mapDomain g ∈ (blobCuts U ν).null q := by
  have hu' : ∀ x ∈ u.support, (blobCuts U ν).IsCut {b, q} (g x) := fun x hx =>
    isCut_of_isSqueezedOn U (by simp) (hu x hx).1 (hu x hx).2 fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      exacts [lt_irrefl _, Finset.mem_singleton.1 hp ▸ hqb]
  have hswap {x} (hx : (blobCuts U ν).IsCut {b, q} x) : (blobCuts U ν).IsCut {q, b} x :=
    Finset.pair_comm b q ▸ hx
  have hq {x} (hx : (blobCuts U ν).IsCut {b, q} x) : (blobCuts U ν).IsCut {q} x :=
    (blobCuts U ν).isCut_mono (by simp) hx
  have hout : ∀ x ∈ u.support, (blobCuts U ν).out b x = (blobCuts U ν).out b (g x) := fun x hx =>
    Quot.sound (hu x hx).2.1
  refine Cuts.mapDomain_mem_null (fun x hx => hq (hu x hx).1) h (fun x hx => hq (hu' x hx))
    (fun x hx => ((blobCuts U ν).res_of_disjoint hbq hqb hne (hu x hx).1 (hu' x hx)
      (hout x hx)).symm) fun x hx y hy => ?_
  have hres {x y} (hx : (blobCuts U ν).IsCut {b, q} x) (hy : (blobCuts U ν).IsCut {b, q} y)
      (h : (blobCuts U ν).out q x = (blobCuts U ν).out q y) :
      (blobCuts U ν).res b x = (blobCuts U ν).res b y :=
    (blobCuts U ν).res_of_disjoint hqb hbq hne.symm (hswap hx) (hswap hy) h
  obtain ⟨-, d, d', hd, hd', hdd⟩ := (hu x hx).2
  obtain ⟨-, c, c', hc, hc', hcc⟩ := (hu y hy).2
  have hiff : (blobCuts U ν).res b (g x) = (blobCuts U ν).res b (g y) ↔
      (blobCuts U ν).res b x = (blobCuts U ν).res b y := by
    change S.restrict _ _ = S.restrict _ _ ↔ S.restrict _ _ = S.restrict _ _
    rw [SystemOfFields.restrict_eq hd, SystemOfFields.restrict_eq hd',
      SystemOfFields.restrict_eq hc, SystemOfFields.restrict_eq hc']
    constructor
    · rintro rfl
      obtain ⟨-, -, -, -, hp, -⟩ := hdd
      obtain ⟨-, -, -, -, hp', -⟩ := hcc
      exact S.restricts_unique hp hp'
    · rintro rfl
      exact hdd.unique hcc
  exact ⟨fun h => (blobCuts U ν).out_of_disjoint hqb hbq hne.symm (hswap (hu' x hx))
      (hswap (hu' y hy)) (hswap (hu x hx).1) (hswap (hu y hy).1) (hout x hx).symm (hout y hy).symm
        (hiff.1 (hres (hu' x hx) (hu' y hy) h)) h,
    fun h => (blobCuts U ν).out_of_disjoint hqb hbq hne.symm (hswap (hu x hx).1)
      (hswap (hu y hy).1) (hswap (hu' x hx)) (hswap (hu' y hy)) (hout x hx) (hout y hy)
        (hiff.2 (hres (hu x hx).1 (hu y hy).1 h)) h⟩

end FurtherProofs.BlobGluing
