/-
The fundamental group of a space obtained by closing up a product.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCyclic
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.OpenCover

/-!
# The fundamental group of a closed-up product

Let a product `F × (a, b)` be embedded as an open subset of a space and let its two ends be
glued to each other by a homeomorphism `G` of `F` that fixes a base point `b`; let the rest of
the space be an open simply connected set `N` that meets the product in `A × (a, b)` for a simply
connected set `A` containing `b`.  The space is then a mapping torus of `G` with a simply
connected piece attached along `A`, and the theorem of Seifert and van Kampen computes its
fundamental group: it is the quotient of the fundamental group of `F` by the relations
`γ = G ∘ γ`.

To state this without quotient spaces, the space is covered by two open sets `U₁ = N ∪ V₁` and
`U₂ = N ∪ V₂`, each the union of `N` with an embedded product `V_i = e_i (F × (a_i, b_i))`, whose
intersection is `N` together with two strips of `V₁`: on the first strip the two embeddings
agree, on the second they differ by `G` and a translation.

## Main results

* `FundamentalGroup.eq_top_of_eq_union`: the generation half of the theorem of Seifert and
  van Kampen for two subsets of a space.
* `FundamentalGroup.map_bijective_of_isOpenEmbedding_prod`: attaching a simply connected set to a
  product `F × J`, with `J` simply connected, along `A × J` with `A` simply connected does not
  change the fundamental group.
* `FundamentalGroup.exists_surjective_ker_eq_of_strips`: the computation, for two embedded
  products and two strips parametrised by arbitrary simply connected spaces;
  `FundamentalGroup.exists_slice_surjective_ker_eq_of_strips` records moreover that the
  surjection is induced by a slice of the product.
* `FundamentalGroup.exists_surjective_ker_eq_of_closedProduct`: the computation for products with
  open intervals, and `FundamentalGroup.exists_slice_surjective_ker_eq_of_closedProduct` with the
  surjection induced by a slice.
-/

open Set unitInterval Topology

namespace FundamentalGroup

/-- Every element of a fundamental group is the class of a loop. -/
private theorem exists_loop_eq {X : Type*} [TopologicalSpace X] {x : X}
    (c : FundamentalGroup X x) :
    ∃ γ : Path x x, c = fromPath (Path.Homotopic.Quotient.mk γ) := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (toPath c)
  exact ⟨γ, congrArg fromPath hγ.symm⟩

section Subsets

variable {P : Type*} [TopologicalSpace P]

/-- **Generation half of the Seifert-van Kampen theorem for two subsets.**  Let `U` and `V` be
open path-connected subsets of a space with path-connected intersection, and let `w ∈ U ∩ V`.
A subgroup of the fundamental group of `U ∪ V` at `w` that contains the images of the
fundamental groups of `U` and of `V` is the whole group. -/
theorem eq_top_of_eq_union {U V W : Set P} (hW : W = U ∪ V) (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsPathConnected U) (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V))
    {w : P} (hwU : w ∈ U) (hwV : w ∈ V) (hwW : w ∈ W) (hUW : U ⊆ W) (hVW : V ⊆ W)
    (S : Subgroup (FundamentalGroup ↥W ⟨w, hwW⟩))
    (hSU : ∀ c : FundamentalGroup ↥U ⟨w, hwU⟩,
      map (ContinuousMap.inclusion hUW) ⟨w, hwU⟩ c ∈ S)
    (hSV : ∀ c : FundamentalGroup ↥V ⟨w, hwV⟩,
      map (ContinuousMap.inclusion hVW) ⟨w, hwV⟩ c ∈ S) : S = ⊤ := by
  subst hW
  refine eq_top_of_isOpen_union (U := Subtype.val ⁻¹' U) (V := Subtype.val ⁻¹' V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) ?_
    (hUc.preimage_coe subset_union_left) (hVc.preimage_coe subset_union_right) ?_
    (w := ⟨w, hwW⟩) ⟨hwU, hwV⟩ S ?_ ?_
  · ext x
    simp only [mem_union, mem_preimage, mem_univ, iff_true]
    exact x.2
  · exact hUVc.preimage_coe (inter_subset_left.trans subset_union_left)
  · intro q hq
    let q' : Path (⟨w, hwU⟩ : ↥U) ⟨w, hwU⟩ :=
      { toFun := fun t => ⟨(q t).1, hq t⟩
        continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
        source' := Subtype.ext (show (q 0).1 = w from congrArg Subtype.val q.source)
        target' := Subtype.ext (show (q 1).1 = w from congrArg Subtype.val q.target) }
    exact hSU (fromPath (Path.Homotopic.Quotient.mk q'))
  · intro q hq
    let q' : Path (⟨w, hwV⟩ : ↥V) ⟨w, hwV⟩ :=
      { toFun := fun t => ⟨(q t).1, hq t⟩
        continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
        source' := Subtype.ext (show (q 0).1 = w from congrArg Subtype.val q.source)
        target' := Subtype.ext (show (q 1).1 = w from congrArg Subtype.val q.target) }
    exact hSV (fromPath (Path.Homotopic.Quotient.mk q'))

/-- If `pb · ρ` is homotopic to `ρ · pt` and `η` is homotopic to `ρ`, then the class of
`η · pt · η⁻¹` is the class of `pb`. -/
theorem mk_trans_trans_symm_eq_of_homotopic {X : Type*} [TopologicalSpace X] {a c : X}
    {pb : Path a a} {ρ η : Path a c} {pt : Path c c} (h : (pb.trans ρ).Homotopic (ρ.trans pt))
    (hη : η.Homotopic ρ) :
    fromPath (Path.Homotopic.Quotient.mk ((η.trans pt).trans η.symm)) =
      fromPath (Path.Homotopic.Quotient.mk pb) := by
  refine congrArg fromPath ?_
  have h1 : Path.Homotopic.Quotient.mk η = Path.Homotopic.Quotient.mk ρ :=
    Path.Homotopic.Quotient.eq.2 hη
  have h2 := Path.Homotopic.Quotient.eq.2 h
  simp only [Path.Homotopic.Quotient.mk_trans] at h2
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h1, ← h2,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

end Subsets

section Cap

variable {P F J : Type*} [TopologicalSpace P] [TopologicalSpace F] [TopologicalSpace J]

/-- **Capping a product.**  Let `ε` embed a product `F × J` with `J` simply connected as an
open subset of a space, and let `N` be an open simply connected set that meets the image of `ε`
in `ε (A × J)` for a simply connected set `A`.  Then a slice `q ↦ ε (q, j)` induces a bijection
from the fundamental group of `F` at a point of `A` to that of the union of `N` and the image
of `ε`. -/
theorem map_bijective_of_isOpenEmbedding_prod [PathConnectedSpace F] [SimplyConnectedSpace J]
    {ε : F × J → P} (hε : IsOpenEmbedding ε) {N : Set P} (hN : IsOpen N)
    (hNs : IsSimplyConnected N) {A : Set F} (hA : IsSimplyConnected A)
    (hNε : N ∩ range ε = ε '' (A ×ˢ univ)) {b₀ : F} (hb₀ : b₀ ∈ A) (j : J) {Y : Set P}
    (hY : Y = N ∪ range ε) (ζ : C(F, ↥Y)) (hζ : ∀ q, (ζ q : P) = ε (q, j)) :
    Function.Bijective (map ζ b₀) := by
  subst hY
  -- the base point
  have hx₀ : ε (b₀, j) ∈ N ∩ range ε := by
    rw [hNε]
    exact ⟨(b₀, j), ⟨hb₀, mem_univ _⟩, rfl⟩
  have hx₀N : ε (b₀, j) ∈ N := hx₀.1
  have hx₀V : ε (b₀, j) ∈ range ε := hx₀.2
  -- the inverse of the embedding
  let Φ : F × J ≃ₜ ↥(range ε) := hε.isEmbedding.toHomeomorph
  have hΦ : ∀ x, Φ x = ⟨ε x, mem_range_self x⟩ := fun x => rfl
  have hΦsymm : ∀ y : ↥(range ε), ε (Φ.symm y) = y := fun y => by
    have h := congrArg Subtype.val (Φ.apply_symm_apply y)
    rwa [hΦ] at h
  let pr : C(↥(range ε), F) := ⟨fun y => (Φ.symm y).1, continuous_fst.comp Φ.symm.continuous⟩
  have hpr : ∀ (x : F × J) (hx : ε x ∈ range ε), pr ⟨ε x, hx⟩ = x.1 := fun x hx => by
    have h : Φ.symm ⟨ε x, hx⟩ = x := by
      rw [Homeomorph.symm_apply_eq, hΦ]
    exact congrArg Prod.fst h
  -- the embedding and the slice as maps to the union
  let ι : C(F × J, ↥(N ∪ range ε)) :=
    ⟨fun x => ⟨ε x, Or.inr (mem_range_self x)⟩, hε.continuous.subtype_mk _⟩
  obtain rfl : ζ = ι.comp (sliceLeft j) := by
    ext q
    exact hζ q
  -- open, path-connected pieces
  have hVo : IsOpen (range ε) := hε.isOpen_range
  have hNc : IsPathConnected N := hNs.isPathConnected
  have hVc : IsPathConnected (range ε) := isPathConnected_range hε.continuous
  have hNVc : IsPathConnected (N ∩ range ε) := by
    rw [hNε]
    exact (hA.isPathConnected.prod isPathConnected_univ).image hε.continuous
  constructor
  · -- injectivity: a left inverse from the universal property
    have hfg : ∀ c : FundamentalGroup ↥(N ∩ range ε) ⟨ε (b₀, j), mem_inter hx₀N hx₀V⟩,
        (1 : FundamentalGroup ↥N ⟨ε (b₀, j), hx₀N⟩ →* FundamentalGroup F (pr ⟨ε (b₀, j), hx₀V⟩))
            (map (ContinuousMap.inclusion inter_subset_left) _ c) =
          map pr ⟨ε (b₀, j), hx₀V⟩ (map (ContinuousMap.inclusion inter_subset_right) _ c) := by
      intro c
      obtain ⟨γ, rfl⟩ := exists_loop_eq c
      · let δ : Path (pr ⟨ε (b₀, j), hx₀V⟩) (pr ⟨ε (b₀, j), hx₀V⟩) :=
          (γ.map (ContinuousMap.inclusion inter_subset_right).continuous).map pr.continuous
        have hδ : ∀ t, δ t ∈ A := by
          intro t
          have h1 : (γ t : P) ∈ ε '' (A ×ˢ univ) := by
            rw [← hNε]
            exact (γ t).2
          obtain ⟨x, hx, hxe⟩ := h1
          have h2 : δ t = pr ⟨ε x, mem_range_self x⟩ := by
            show pr _ = pr _
            congr 1
            exact Subtype.ext hxe.symm
          rw [h2, hpr]
          exact hx.1
        have hδ0 : pr ⟨ε (b₀, j), hx₀V⟩ ∈ A := by
          have := hδ 0
          rwa [δ.source] at this
        have h3 : δ.Homotopic (Path.refl _) :=
          Path.Homotopic.of_forall_mem_of_isSimplyConnected hA δ (Path.refl _) hδ
            (fun _ => hδ0)
        show (1 : FundamentalGroup F _) = fromPath (Path.Homotopic.Quotient.mk δ)
        exact (congrArg fromPath (Path.Homotopic.Quotient.eq.2 h3)).symm
    obtain ⟨h, ⟨-, hg⟩, -⟩ := existsUnique_monoidHom_of_union
      ⟨N, hN, inter_eq_self_of_subset_right subset_union_left⟩
      ⟨range ε, hVo, inter_eq_self_of_subset_right subset_union_right⟩ hNc hVc hNVc hx₀N hx₀V
      1 (map pr ⟨ε (b₀, j), hx₀V⟩) hfg
    let ζ' : C(F, ↥(range ε)) :=
      ⟨fun q => ⟨ε (q, j), mem_range_self _⟩,
        (hε.continuous.comp (Continuous.prodMk_left j)).subtype_mk _⟩
    have e1 : ∀ α : FundamentalGroup F b₀,
        h (map (ι.comp (sliceLeft j)) b₀ α) = map (pr.comp ζ') b₀ α := by
      intro α
      have e2 : map (ι.comp (sliceLeft j)) b₀ α =
          map (ContinuousMap.inclusion subset_union_right) ⟨ε (b₀, j), hx₀V⟩
            (map ζ' b₀ α) := by
        induction α using Quotient.inductionOn with
        | _ l => rfl
      rw [e2]
      exact (DFunLike.congr_fun hg (map ζ' b₀ α)).trans (map_comp_apply pr ζ' b₀ α).symm
    have hid : (ContinuousMap.id F).comp (pr.comp ζ') = ContinuousMap.id F := by
      ext q
      exact hpr (q, j) _
    intro α β hαβ
    refine map_injective_of_comp_eq_id (pr.comp ζ') (ContinuousMap.id F) hid b₀ ?_
    rw [← e1, ← e1, hαβ]
  · -- surjectivity: generation by the two pieces
    have hS := eq_top_of_eq_union (W := N ∪ range ε) rfl hN hVo hNc hVc hNVc hx₀N hx₀V
      (Or.inl hx₀N) subset_union_left subset_union_right
      (map (ι.comp (sliceLeft j)) b₀).range ?_ ?_
    · intro c
      have hc : c ∈ (map (ι.comp (sliceLeft j)) b₀).range := by
        rw [hS]
        exact Subgroup.mem_top c
      exact hc
    · intro c
      have : SimplyConnectedSpace ↥N := hNs
      rw [Subsingleton.elim c 1, map_one]
      exact Subgroup.one_mem _
    · intro c
      obtain ⟨q, rfl⟩ := exists_loop_eq c
      · let q' : Path ((b₀, j) : F × J) (b₀, j) :=
          { toFun := fun t => Φ.symm (q t)
            continuous_toFun := Φ.symm.continuous.comp q.continuous
            source' := by
              rw [q.source, Homeomorph.symm_apply_eq, hΦ]
            target' := by
              rw [q.target, Homeomorph.symm_apply_eq, hΦ] }
        refine ⟨fstMulEquiv b₀ j (fromPath (Path.Homotopic.Quotient.mk q')), ?_⟩
        have e3 : map (sliceLeft j) b₀
            (fstMulEquiv b₀ j (fromPath (Path.Homotopic.Quotient.mk q'))) =
            fromPath (Path.Homotopic.Quotient.mk q') := by
          rw [← fstMulEquiv_symm_apply, MulEquiv.symm_apply_apply]
        have e4 : map (ι.comp (sliceLeft j)) b₀
            (fstMulEquiv b₀ j (fromPath (Path.Homotopic.Quotient.mk q'))) =
            map ι (b₀, j) (map (sliceLeft j) b₀
              (fstMulEquiv b₀ j (fromPath (Path.Homotopic.Quotient.mk q')))) :=
          map_comp_apply ι (sliceLeft j) b₀ _
        rw [e4, e3]
        refine congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext ?_)))
        intro t
        exact Subtype.ext (hΦsymm (q t))

end Cap

section Strips

variable {P F J₁ J₂ Jp Jm : Type*} [TopologicalSpace P] [TopologicalSpace F]
  [TopologicalSpace J₁] [TopologicalSpace J₂] [TopologicalSpace Jp] [TopologicalSpace Jm]

/-- **The fundamental group of a closed-up product, for strips over simply connected spaces.**
Let `ε₁` and `ε₂` embed products `F × J₁` and `F × J₂` as open subsets of a space, let `N` be
an open simply connected set that meets the image of `ε_i` in `ε_i (A × J_i)` for a simply
connected set `A`, and put `U_i = N ∪ ε_i (F × J_i)`.  Suppose that `U₁ ∩ U₂` is the union of
`N` and of the disjoint images of two further open embeddings `εp` and `εm` of products of `F`
with simply connected spaces, and that at one level of each of them
`εp (q, jp) = ε₁ (q, l₁) = ε₂ (q, l₂)` and `εm (q, jm) = ε₁ (q, l₁') = ε₂ (G q, l₂')` for a
homeomorphism `G` of `F` fixing the point `b` of `A`.  Then `U₁ ∪ U₂` is path-connected, and the
slice `q ↦ εp (q, jp)` induces a surjection from the fundamental group of `F` at `b` onto that
of `U₁ ∪ U₂` whose kernel is normally generated by the elements `[l]⁻¹ * [G ∘ l]`: the surjection
sends the class of a loop `l` of `F` to the class of every loop of `U₁ ∪ U₂` that runs through
the points `εp (l t, jp)`. -/
theorem exists_slice_surjective_ker_eq_of_strips [PathConnectedSpace F]
    [SimplyConnectedSpace J₁]
    [SimplyConnectedSpace J₂] [SimplyConnectedSpace Jp] [SimplyConnectedSpace Jm]
    {ε₁ : F × J₁ → P} {ε₂ : F × J₂ → P} {εp : F × Jp → P} {εm : F × Jm → P}
    (hε₁ : IsOpenEmbedding ε₁) (hε₂ : IsOpenEmbedding ε₂) (hεp : IsOpenEmbedding εp)
    (hεm : IsOpenEmbedding εm) {N U₁ U₂ : Set P} {A : Set F} {b : F} (hN : IsOpen N)
    (hNs : IsSimplyConnected N) (hA : IsSimplyConnected A) (hb : b ∈ A)
    (hU₁ : U₁ = N ∪ range ε₁) (hU₂ : U₂ = N ∪ range ε₂)
    (hN₁ : N ∩ range ε₁ = ε₁ '' (A ×ˢ univ)) (hN₂ : N ∩ range ε₂ = ε₂ '' (A ×ˢ univ))
    (hNp : N ∩ range εp = εp '' (A ×ˢ univ)) (hNm : N ∩ range εm = εm '' (A ×ˢ univ))
    (hinter : U₁ ∩ U₂ = (N ∪ range εp) ∪ (N ∪ range εm))
    (hdisj : Disjoint (range εp) (range εm)) (G : F ≃ₜ F) (hGb : G b = b)
    (jp : Jp) (jm : Jm) (l₁ l₁' : J₁) (l₂ l₂' : J₂)
    (hp₁ : ∀ q, εp (q, jp) = ε₁ (q, l₁)) (hp₂ : ∀ q, εp (q, jp) = ε₂ (q, l₂))
    (hm₁ : ∀ q, εm (q, jm) = ε₁ (q, l₁')) (hm₂ : ∀ q, εm (q, jm) = ε₂ (G q, l₂')) :
    IsPathConnected (U₁ ∪ U₂) ∧
      ∃ (hx₀ : εp (b, jp) ∈ U₁ ∪ U₂)
        (π : FundamentalGroup F b →* FundamentalGroup ↥(U₁ ∪ U₂) ⟨εp (b, jp), hx₀⟩),
        (∀ (l : Path b b)
            (γ : Path (⟨εp (b, jp), hx₀⟩ : ↥(U₁ ∪ U₂)) ⟨εp (b, jp), hx₀⟩),
            (∀ t, (γ t : P) = εp (l t, jp)) →
              π (fromPath (Path.Homotopic.Quotient.mk l)) =
                fromPath (Path.Homotopic.Quotient.mk γ)) ∧
          Function.Surjective π ∧
          π.ker = Subgroup.normalClosure
            {g | ∃ l : Path b b, g = (fromPath (Path.Homotopic.Quotient.mk l))⁻¹ *
              fromPath (Path.Homotopic.Quotient.mk
                ((l.map G.continuous).cast hGb.symm hGb.symm))} := by
  subst hU₁ hU₂
  -- the base points and the slices of `b` lie in `N`
  have hmemN₁ : ∀ s, ε₁ (b, s) ∈ N := fun s => by
    have h : ε₁ (b, s) ∈ N ∩ range ε₁ := by
      rw [hN₁]
      exact ⟨(b, s), ⟨hb, mem_univ _⟩, rfl⟩
    exact h.1
  have hmemN₂ : ∀ s, ε₂ (b, s) ∈ N := fun s => by
    have h : ε₂ (b, s) ∈ N ∩ range ε₂ := by
      rw [hN₂]
      exact ⟨(b, s), ⟨hb, mem_univ _⟩, rfl⟩
    exact h.1
  have hx₀N : εp (b, jp) ∈ N := by
    rw [hp₁]
    exact hmemN₁ l₁
  have hx₁N : εm (b, jm) ∈ N := by
    rw [hm₁]
    exact hmemN₁ l₁'
  have hx₀U₁ : εp (b, jp) ∈ N ∪ range ε₁ := Or.inl hx₀N
  have hx₀U₂ : εp (b, jp) ∈ N ∪ range ε₂ := Or.inl hx₀N
  -- the pieces
  have hNc : IsPathConnected N := hNs.isPathConnected
  have hYpo : IsOpen (N ∪ range εp) := hN.union hεp.isOpen_range
  have hYmo : IsOpen (N ∪ range εm) := hN.union hεm.isOpen_range
  have hU₁o : IsOpen (N ∪ range ε₁) := hN.union hε₁.isOpen_range
  have hU₂o : IsOpen (N ∪ range ε₂) := hN.union hε₂.isOpen_range
  have hYpc : IsPathConnected (N ∪ range εp) :=
    hNc.union (isPathConnected_range hεp.continuous) ⟨εp (b, jp), hx₀N, mem_range_self _⟩
  have hYmc : IsPathConnected (N ∪ range εm) :=
    hNc.union (isPathConnected_range hεm.continuous) ⟨εm (b, jm), hx₁N, mem_range_self _⟩
  have hU₁c : IsPathConnected (N ∪ range ε₁) :=
    hNc.union (isPathConnected_range hε₁.continuous) ⟨ε₁ (b, l₁), hmemN₁ l₁, mem_range_self _⟩
  have hU₂c : IsPathConnected (N ∪ range ε₂) :=
    hNc.union (isPathConnected_range hε₂.continuous) ⟨ε₂ (b, l₂), hmemN₂ l₂, mem_range_self _⟩
  have hYpm : (N ∪ range εp) ∩ (N ∪ range εm) = N := by
    rw [← union_inter_distrib_left, hdisj.inter_eq, union_empty]
  have hYpmc : IsPathConnected ((N ∪ range εp) ∩ (N ∪ range εm)) := by
    rw [hYpm]
    exact hNc
  have hWc : IsPathConnected ((N ∪ range ε₁) ∩ (N ∪ range ε₂)) := by
    rw [hinter]
    exact hYpc.union hYmc ⟨εp (b, jp), Or.inl hx₀N, Or.inl hx₀N⟩
  have hYpW : N ∪ range εp ⊆ (N ∪ range ε₁) ∩ (N ∪ range ε₂) := by
    rw [hinter]
    exact subset_union_left
  have hYmW : N ∪ range εm ⊆ (N ∪ range ε₁) ∩ (N ∪ range ε₂) := by
    rw [hinter]
    exact subset_union_right
  have hYmU₁ : N ∪ range εm ⊆ N ∪ range ε₁ := hYmW.trans inter_subset_left
  have hYmU₂ : N ∪ range εm ⊆ N ∪ range ε₂ := hYmW.trans inter_subset_right
  -- the slices
  let ζp : C(F, ↥(N ∪ range εp)) :=
    ⟨fun q => ⟨εp (q, jp), Or.inr (mem_range_self _)⟩,
      (hεp.continuous.comp (Continuous.prodMk_left jp)).subtype_mk _⟩
  let ζm : C(F, ↥(N ∪ range εm)) :=
    ⟨fun q => ⟨εm (q, jm), Or.inr (mem_range_self _)⟩,
      (hεm.continuous.comp (Continuous.prodMk_left jm)).subtype_mk _⟩
  let ζ₁ : C(F, ↥(N ∪ range ε₁)) :=
    (ContinuousMap.inclusion (hYpW.trans inter_subset_left)).comp ζp
  let ζ₂ : C(F, ↥(N ∪ range ε₂)) :=
    (ContinuousMap.inclusion (hYpW.trans inter_subset_right)).comp ζp
  have hbp : Function.Bijective (map ζp b) :=
    map_bijective_of_isOpenEmbedding_prod hεp hN hNs hA hNp hb jp rfl ζp fun _ => rfl
  have hbm : Function.Bijective (map ζm b) :=
    map_bijective_of_isOpenEmbedding_prod hεm hN hNs hA hNm hb jm rfl ζm fun _ => rfl
  have hb₁ : Function.Bijective (map ζ₁ b) :=
    map_bijective_of_isOpenEmbedding_prod hε₁ hN hNs hA hN₁ hb l₁ rfl ζ₁ fun q => hp₁ q
  have hb₂ : Function.Bijective (map ζ₂ b) :=
    map_bijective_of_isOpenEmbedding_prod hε₂ hN hNs hA hN₂ hb l₂ rfl ζ₂ fun q => hp₂ q
  -- the two tracks of the base point, inside `N`
  have : SimplyConnectedSpace ↥N := hNs
  let θ₁ : C(J₁, ↥N) :=
    ⟨fun s => ⟨ε₁ (b, s), hmemN₁ s⟩,
      (hε₁.continuous.comp (Continuous.prodMk_right b)).subtype_mk _⟩
  let θ₂ : C(J₂, ↥N) :=
    ⟨fun s => ⟨ε₂ (b, s), hmemN₂ s⟩,
      (hε₂.continuous.comp (Continuous.prodMk_right b)).subtype_mk _⟩
  let τ₁ : Path l₁ l₁' := PathConnectedSpace.somePath l₁ l₁'
  let τ₂ : Path l₂ l₂' := PathConnectedSpace.somePath l₂ l₂'
  let η : Path (⟨εp (b, jp), hx₀N⟩ : ↥N) ⟨εm (b, jm), hx₁N⟩ :=
    (τ₁.map θ₁.continuous).cast (Subtype.ext (hp₁ b)) (Subtype.ext (hm₁ b))
  let ρ : Path (⟨εp (b, jp), hx₀N⟩ : ↥N) ⟨εm (b, jm), hx₁N⟩ :=
    (τ₂.map θ₂.continuous).cast (Subtype.ext (hp₂ b))
      (Subtype.ext ((hm₂ b).trans (congrArg (fun q => ε₂ (q, l₂')) hGb)))
  have hηρ : η.Homotopic ρ := SimplyConnectedSpace.paths_homotopic η ρ
  let ηm : Path (⟨εp (b, jp), Or.inl hx₀N⟩ : ↥(N ∪ range εm)) ⟨εm (b, jm), Or.inl hx₁N⟩ :=
    η.map (ContinuousMap.inclusion (subset_union_left : N ⊆ N ∪ range εm)).continuous
  -- the loop of the second strip carried back to the base point
  let ℓm : Path b b →
      Path (⟨εp (b, jp), Or.inl hx₀N⟩ : ↥(N ∪ range εm)) ⟨εp (b, jp), Or.inl hx₀N⟩ :=
    fun γ => (ηm.trans (γ.map ζm.continuous)).trans ηm.symm
  -- its image in the first piece: the slice of the loop
  have K1 : ∀ γ : Path b b,
      map (ContinuousMap.inclusion hYmU₁) ⟨εp (b, jp), Or.inl hx₀N⟩
          (fromPath (Path.Homotopic.Quotient.mk (ℓm γ))) =
        map ζ₁ b (fromPath (Path.Homotopic.Quotient.mk γ)) := by
    intro γ
    let k₁ : C(↥(N ∪ range εm), ↥(N ∪ range ε₁)) := ContinuousMap.inclusion hYmU₁
    refine (map_mk_trans_trans_symm k₁ ηm (γ.map ζm.continuous)).trans ?_
    show fromPath (Path.Homotopic.Quotient.mk (((ηm.map k₁.continuous).trans
        ((γ.map ζm.continuous).map k₁.continuous)).trans (ηm.map k₁.continuous).symm)) =
      fromPath (Path.Homotopic.Quotient.mk (γ.map ζ₁.continuous))
    refine mk_trans_trans_symm_eq_of_homotopic (ρ := ηm.map k₁.continuous) ?_
      (Path.Homotopic.refl _)
    let Ψ₁ : C(F × J₁, ↥(N ∪ range ε₁)) :=
      ⟨fun x => ⟨ε₁ x, Or.inr (mem_range_self x)⟩, hε₁.continuous.subtype_mk _⟩
    let G₁ : C(I × I, ↥(N ∪ range ε₁)) :=
      Ψ₁.comp ⟨fun z => (γ z.1, τ₁ z.2), by fun_prop⟩
    refine Path.Homotopic.of_square G₁ _ _ _ _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
      (fun s => ?_)
    · refine Subtype.ext ?_
      show εp (γ s, jp) = ε₁ (γ s, τ₁ 0)
      rw [τ₁.source]
      exact hp₁ _
    · refine Subtype.ext ?_
      show ε₁ (b, τ₁ s) = ε₁ (γ 1, τ₁ s)
      rw [γ.target]
    · refine Subtype.ext ?_
      show ε₁ (b, τ₁ s) = ε₁ (γ 0, τ₁ s)
      rw [γ.source]
    · refine Subtype.ext ?_
      show εm (γ s, jm) = ε₁ (γ s, τ₁ 1)
      rw [τ₁.target]
      exact hm₁ _
  -- its image in the second piece: the slice of the image of the loop under `G`
  have K2 : ∀ γ : Path b b,
      map (ContinuousMap.inclusion hYmU₂) ⟨εp (b, jp), Or.inl hx₀N⟩
          (fromPath (Path.Homotopic.Quotient.mk (ℓm γ))) =
        map ζ₂ b (fromPath (Path.Homotopic.Quotient.mk
          ((γ.map G.continuous).cast hGb.symm hGb.symm))) := by
    intro γ
    let k₂ : C(↥(N ∪ range εm), ↥(N ∪ range ε₂)) := ContinuousMap.inclusion hYmU₂
    refine (map_mk_trans_trans_symm k₂ ηm (γ.map ζm.continuous)).trans ?_
    let ρ₂ : Path (⟨εp (b, jp), hx₀U₂⟩ : ↥(N ∪ range ε₂)) ⟨εm (b, jm), Or.inl hx₁N⟩ :=
      ρ.map (ContinuousMap.inclusion (subset_union_left : N ⊆ N ∪ range ε₂)).continuous
    have hη₂ : (ηm.map k₂.continuous).Homotopic ρ₂ :=
      Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
        (hηρ.map (ContinuousMap.inclusion (subset_union_left : N ⊆ N ∪ range ε₂)))
    show fromPath (Path.Homotopic.Quotient.mk (((ηm.map k₂.continuous).trans
        ((γ.map ζm.continuous).map k₂.continuous)).trans (ηm.map k₂.continuous).symm)) =
      fromPath (Path.Homotopic.Quotient.mk
        (((γ.map G.continuous).cast hGb.symm hGb.symm).map ζ₂.continuous))
    refine mk_trans_trans_symm_eq_of_homotopic (ρ := ρ₂) ?_ hη₂
    let Ψ₂ : C(F × J₂, ↥(N ∪ range ε₂)) :=
      ⟨fun x => ⟨ε₂ x, Or.inr (mem_range_self x)⟩, hε₂.continuous.subtype_mk _⟩
    let G₂ : C(I × I, ↥(N ∪ range ε₂)) :=
      Ψ₂.comp ⟨fun z => (G (γ z.1), τ₂ z.2), by fun_prop⟩
    refine Path.Homotopic.of_square G₂ _ _ _ _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
      (fun s => ?_)
    · refine Subtype.ext ?_
      show εp (G (γ s), jp) = ε₂ (G (γ s), τ₂ 0)
      rw [τ₂.source]
      exact hp₂ _
    · refine Subtype.ext ?_
      show ε₂ (b, τ₂ s) = ε₂ (G (γ 1), τ₂ s)
      rw [γ.target, hGb]
    · refine Subtype.ext ?_
      show ε₂ (b, τ₂ s) = ε₂ (G (γ 0), τ₂ s)
      rw [γ.source, hGb]
    · refine Subtype.ext ?_
      show εm (γ s, jm) = ε₂ (G (γ s), τ₂ 1)
      rw [τ₂.target]
      exact hm₂ _
  -- every class of the second strip at the base point is of this form
  have hgen : ∀ c : FundamentalGroup ↥(N ∪ range εm) ⟨εp (b, jp), Or.inl hx₀N⟩,
      ∃ γ : Path b b, c = fromPath (Path.Homotopic.Quotient.mk (ℓm γ)) := by
    intro c
    obtain ⟨α, hα⟩ := hbm.2 (fundamentalGroupMulEquivOfPath ηm c)
    obtain ⟨γ, rfl⟩ := exists_loop_eq α
    refine ⟨γ, ?_⟩
    have h1 : fundamentalGroupMulEquivOfPath ηm.symm (fundamentalGroupMulEquivOfPath ηm c) = c :=
      fundamentalGroupMulEquivOfPath_symm_apply ηm c
    have h2 : fromPath (Path.Homotopic.Quotient.mk (ℓm γ)) =
        fundamentalGroupMulEquivOfPath ηm.symm
          (fromPath (Path.Homotopic.Quotient.mk (γ.map ζm.continuous))) :=
      mk_trans_trans_symm ηm (γ.map ζm.continuous)
    exact h1.symm.trans ((congrArg (fundamentalGroupMulEquivOfPath ηm.symm) hα.symm).trans
      h2.symm)
  -- the quotient by the relations
  let R : Set (FundamentalGroup F b) :=
    {g | ∃ l : Path b b, g = (fromPath (Path.Homotopic.Quotient.mk l))⁻¹ *
      fromPath (Path.Homotopic.Quotient.mk ((l.map G.continuous).cast hGb.symm hGb.symm))}
  let qm : FundamentalGroup F b →* FundamentalGroup F b ⧸ Subgroup.normalClosure R :=
    QuotientGroup.mk' _
  have hqm : ∀ l : Path b b,
      qm (fromPath (Path.Homotopic.Quotient.mk l)) =
        qm (fromPath (Path.Homotopic.Quotient.mk
          ((l.map G.continuous).cast hGb.symm hGb.symm))) :=
    fun l => QuotientGroup.eq.2 (Subgroup.subset_normalClosure ⟨l, rfl⟩)
  let ψ₁ : FundamentalGroup F b ≃* FundamentalGroup ↥(N ∪ range ε₁) ⟨εp (b, jp), hx₀U₁⟩ :=
    MulEquiv.ofBijective (map ζ₁ b) hb₁
  let ψ₂ : FundamentalGroup F b ≃* FundamentalGroup ↥(N ∪ range ε₂) ⟨εp (b, jp), hx₀U₂⟩ :=
    MulEquiv.ofBijective (map ζ₂ b) hb₂
  let f₁ : FundamentalGroup ↥(N ∪ range ε₁) ⟨εp (b, jp), hx₀U₁⟩ →*
      FundamentalGroup F b ⧸ Subgroup.normalClosure R := qm.comp ψ₁.symm.toMonoidHom
  let f₂ : FundamentalGroup ↥(N ∪ range ε₂) ⟨εp (b, jp), hx₀U₂⟩ →*
      FundamentalGroup F b ⧸ Subgroup.normalClosure R := qm.comp ψ₂.symm.toMonoidHom
  have hf₁ : ∀ α, f₁ (map ζ₁ b α) = qm α := fun α => congrArg qm (ψ₁.symm_apply_apply α)
  have hf₂ : ∀ α, f₂ (map ζ₂ b α) = qm α := fun α => congrArg qm (ψ₂.symm_apply_apply α)
  -- the two homomorphisms agree on the intersection
  have hfg : ∀ c : FundamentalGroup ↥((N ∪ range ε₁) ∩ (N ∪ range ε₂))
      ⟨εp (b, jp), mem_inter hx₀U₁ hx₀U₂⟩,
      f₁ (map (ContinuousMap.inclusion inter_subset_left) _ c) =
        f₂ (map (ContinuousMap.inclusion inter_subset_right) _ c) := by
    have hS := eq_top_of_eq_union hinter hYpo hYmo hYpc hYmc hYpmc (Or.inl hx₀N) (Or.inl hx₀N)
      (mem_inter hx₀U₁ hx₀U₂) hYpW hYmW
      (MonoidHom.eqLocus (f₁.comp (map (ContinuousMap.inclusion inter_subset_left) _))
        (f₂.comp (map (ContinuousMap.inclusion inter_subset_right) _))) ?_ ?_
    · intro c
      have hc : c ∈ MonoidHom.eqLocus
          (f₁.comp (map (ContinuousMap.inclusion inter_subset_left) _))
          (f₂.comp (map (ContinuousMap.inclusion inter_subset_right) _)) := by
        rw [hS]
        exact Subgroup.mem_top c
      exact hc
    · intro c
      obtain ⟨α, rfl⟩ := hbp.2 c
      have e1 : map (ContinuousMap.inclusion inter_subset_left) _
          (map (ContinuousMap.inclusion hYpW) ⟨εp (b, jp), Or.inl hx₀N⟩ (map ζp b α)) =
          map ζ₁ b α := by
        obtain ⟨γ, rfl⟩ := exists_loop_eq α
        rfl
      have e2 : map (ContinuousMap.inclusion inter_subset_right) _
          (map (ContinuousMap.inclusion hYpW) ⟨εp (b, jp), Or.inl hx₀N⟩ (map ζp b α)) =
          map ζ₂ b α := by
        obtain ⟨γ, rfl⟩ := exists_loop_eq α
        rfl
      exact (congrArg f₁ e1).trans ((hf₁ α).trans ((hf₂ α).symm.trans (congrArg f₂ e2).symm))
    · intro c
      obtain ⟨γ, rfl⟩ := hgen c
      have e1 : map (ContinuousMap.inclusion inter_subset_left) _
          (map (ContinuousMap.inclusion hYmW) ⟨εp (b, jp), Or.inl hx₀N⟩
            (fromPath (Path.Homotopic.Quotient.mk (ℓm γ)))) =
          map ζ₁ b (fromPath (Path.Homotopic.Quotient.mk γ)) := K1 γ
      have e2 : map (ContinuousMap.inclusion inter_subset_right) _
          (map (ContinuousMap.inclusion hYmW) ⟨εp (b, jp), Or.inl hx₀N⟩
            (fromPath (Path.Homotopic.Quotient.mk (ℓm γ)))) =
          map ζ₂ b (fromPath (Path.Homotopic.Quotient.mk
            ((γ.map G.continuous).cast hGb.symm hGb.symm))) := K2 γ
      exact (congrArg f₁ e1).trans ((hf₁ _).trans ((hqm γ).trans
        ((hf₂ _).symm.trans (congrArg f₂ e2).symm)))
  obtain ⟨h, ⟨hh₁, -⟩, -⟩ := existsUnique_monoidHom_of_union
    ⟨N ∪ range ε₁, hU₁o, inter_eq_self_of_subset_right subset_union_left⟩
    ⟨N ∪ range ε₂, hU₂o, inter_eq_self_of_subset_right subset_union_right⟩
    hU₁c hU₂c hWc hx₀U₁ hx₀U₂ f₁ f₂ hfg
  -- the homomorphism
  let ζ : C(F, ↥((N ∪ range ε₁) ∪ (N ∪ range ε₂))) :=
    (ContinuousMap.inclusion subset_union_left).comp ζ₁
  have hπ₁ : ∀ α, map ζ b α =
      map (ContinuousMap.inclusion subset_union_left) ⟨εp (b, jp), hx₀U₁⟩ (map ζ₁ b α) :=
    fun α => map_comp_apply _ ζ₁ b α
  have hπ₂ : ∀ α, map ζ b α =
      map (ContinuousMap.inclusion subset_union_right) ⟨εp (b, jp), hx₀U₂⟩ (map ζ₂ b α) := by
    intro α
    obtain ⟨γ, rfl⟩ := exists_loop_eq α
    rfl
  refine ⟨hU₁c.union hU₂c ⟨_, hx₀U₁, hx₀U₂⟩, mem_union_left _ hx₀U₁, map ζ b, ?_, ?_, ?_⟩
  · -- the homomorphism is induced by the slice
    intro l γ hγ
    have e : γ = l.map ζ.continuous := Path.ext (funext fun t => Subtype.ext (hγ t))
    rw [e]
    rfl
  · -- surjectivity
    have hS := eq_top_of_eq_union (W := (N ∪ range ε₁) ∪ (N ∪ range ε₂)) rfl hU₁o hU₂o hU₁c
      hU₂c hWc hx₀U₁ hx₀U₂ (mem_union_left _ hx₀U₁) subset_union_left subset_union_right
      (map ζ b).range ?_ ?_
    · intro c
      have hc : c ∈ (map ζ b).range := by
        rw [hS]
        exact Subgroup.mem_top c
      exact hc
    · intro c
      obtain ⟨α, rfl⟩ := hb₁.2 c
      exact ⟨α, hπ₁ α⟩
    · intro c
      obtain ⟨α, rfl⟩ := hb₂.2 c
      exact ⟨α, hπ₂ α⟩
  · -- the kernel
    have hle : Subgroup.normalClosure R ≤ (map ζ b).ker := by
      refine @Subgroup.normalClosure_le_normal _ _ _ _ (MonoidHom.normal_ker (map ζ b)) ?_
      rintro g ⟨l, rfl⟩
      have h3 : map ζ b (fromPath (Path.Homotopic.Quotient.mk l)) =
          map ζ b (fromPath (Path.Homotopic.Quotient.mk
            ((l.map G.continuous).cast hGb.symm hGb.symm))) := by
        refine (hπ₁ _).trans (Eq.trans ?_ (hπ₂ _).symm)
        rw [← K1 l, ← K2 l]
        rfl
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact h3
    refine le_antisymm (fun α hα => ?_) hle
    have h2 : h (map ζ b α) = qm α :=
      (congrArg h (hπ₁ α)).trans ((DFunLike.congr_fun hh₁ (map ζ₁ b α)).trans (hf₁ α))
    have h1 : qm α = 1 :=
      h2.symm.trans ((congrArg h (MonoidHom.mem_ker.1 hα)).trans (map_one h))
    exact (QuotientGroup.eq_one_iff α).1 h1

/-- **The fundamental group of a closed-up product, for strips over simply connected spaces.**
Let `ε₁` and `ε₂` embed products `F × J₁` and `F × J₂` as open subsets of a space, let `N` be
an open simply connected set that meets the image of `ε_i` in `ε_i (A × J_i)` for a simply
connected set `A`, and put `U_i = N ∪ ε_i (F × J_i)`.  Suppose that `U₁ ∩ U₂` is the union of
`N` and of the disjoint images of two further open embeddings `εp` and `εm` of products of `F`
with simply connected spaces, and that at one level of each of them
`εp (q, jp) = ε₁ (q, l₁) = ε₂ (q, l₂)` and `εm (q, jm) = ε₁ (q, l₁') = ε₂ (G q, l₂')` for a
homeomorphism `G` of `F` fixing the point `b` of `A`.  Then `U₁ ∪ U₂` is path-connected, and the
slice `q ↦ εp (q, jp)` induces a surjection from the fundamental group of `F` at `b` onto that
of `U₁ ∪ U₂` whose kernel is normally generated by the elements `[l]⁻¹ * [G ∘ l]`. -/
theorem exists_surjective_ker_eq_of_strips [PathConnectedSpace F] [SimplyConnectedSpace J₁]
    [SimplyConnectedSpace J₂] [SimplyConnectedSpace Jp] [SimplyConnectedSpace Jm]
    {ε₁ : F × J₁ → P} {ε₂ : F × J₂ → P} {εp : F × Jp → P} {εm : F × Jm → P}
    (hε₁ : IsOpenEmbedding ε₁) (hε₂ : IsOpenEmbedding ε₂) (hεp : IsOpenEmbedding εp)
    (hεm : IsOpenEmbedding εm) {N U₁ U₂ : Set P} {A : Set F} {b : F} (hN : IsOpen N)
    (hNs : IsSimplyConnected N) (hA : IsSimplyConnected A) (hb : b ∈ A)
    (hU₁ : U₁ = N ∪ range ε₁) (hU₂ : U₂ = N ∪ range ε₂)
    (hN₁ : N ∩ range ε₁ = ε₁ '' (A ×ˢ univ)) (hN₂ : N ∩ range ε₂ = ε₂ '' (A ×ˢ univ))
    (hNp : N ∩ range εp = εp '' (A ×ˢ univ)) (hNm : N ∩ range εm = εm '' (A ×ˢ univ))
    (hinter : U₁ ∩ U₂ = (N ∪ range εp) ∪ (N ∪ range εm))
    (hdisj : Disjoint (range εp) (range εm)) (G : F ≃ₜ F) (hGb : G b = b)
    (jp : Jp) (jm : Jm) (l₁ l₁' : J₁) (l₂ l₂' : J₂)
    (hp₁ : ∀ q, εp (q, jp) = ε₁ (q, l₁)) (hp₂ : ∀ q, εp (q, jp) = ε₂ (q, l₂))
    (hm₁ : ∀ q, εm (q, jm) = ε₁ (q, l₁')) (hm₂ : ∀ q, εm (q, jm) = ε₂ (G q, l₂')) :
    IsPathConnected (U₁ ∪ U₂) ∧
      ∃ (hx₀ : εp (b, jp) ∈ U₁ ∪ U₂)
        (π : FundamentalGroup F b →* FundamentalGroup ↥(U₁ ∪ U₂) ⟨εp (b, jp), hx₀⟩),
        Function.Surjective π ∧
          π.ker = Subgroup.normalClosure
            {g | ∃ l : Path b b, g = (fromPath (Path.Homotopic.Quotient.mk l))⁻¹ *
              fromPath (Path.Homotopic.Quotient.mk
                ((l.map G.continuous).cast hGb.symm hGb.symm))} := by
  obtain ⟨hpc, hx₀, π, -, hπ, hker⟩ := exists_slice_surjective_ker_eq_of_strips hε₁ hε₂ hεp hεm
    hN hNs hA hb hU₁ hU₂ hN₁ hN₂ hNp hNm hinter hdisj G hGb jp jm l₁ l₁' l₂ l₂' hp₁ hp₂ hm₁ hm₂
  exact ⟨hpc, hx₀, π, hπ, hker⟩

end Strips

/-- **The fundamental group of a closed-up product.**  Let `e₁` and `e₂` embed the products
`F × (a₁, b₁)` and `F × (a₂, b₂)` as open subsets `V₁`, `V₂` of a space, let `N` be an open simply
connected set with `N ∩ V_i = e_i (A × (a_i, b_i))` for a simply connected set `A`, and put
`U_i = N ∪ V_i`.  Suppose that `U₁ ∩ U₂` is the union of `N` and the two strips
`e₁ (F × (a₁, c₁))` and `e₁ (F × (d₁, b₁))` with `c₁ ≤ d₁`, that `e₁ (q, s) = e₂ (q, s)` on the
first strip and that `e₁ (q, s) = e₂ (G q, s - κ)` on the second, for a homeomorphism `G` of `F`
fixing a point `b` of `A`.  Then `U₁ ∪ U₂` is path-connected, and for a level `s₀` of the first
strip the slice `q ↦ e₁ (q, s₀)` induces a surjection from the fundamental group of `F` at `b`
onto that of `U₁ ∪ U₂` whose kernel is normally generated by the elements `[l]⁻¹ * [G ∘ l]`,
for `l` a loop at `b`: the surjection sends the class of a loop `l` of `F` to the class of every
loop of `U₁ ∪ U₂` that runs through the points `e₁ (l t, s₀)`. -/
theorem exists_slice_surjective_ker_eq_of_closedProduct
    {P F : Type} [TopologicalSpace P] [TopologicalSpace F] [PathConnectedSpace F]
    {N U₁ U₂ : Set P} {A : Set F} {b : F}
    (e₁ e₂ : F × ℝ → P) {a₁ b₁ c₁ d₁ a₂ b₂ κ : ℝ}
    (hac : a₁ < c₁) (hcd : c₁ ≤ d₁) (hdb : d₁ < b₁)
    (he₁ : Topology.IsOpenEmbedding fun x : F × Ioo a₁ b₁ => e₁ (x.1, x.2))
    (he₂ : Topology.IsOpenEmbedding fun x : F × Ioo a₂ b₂ => e₂ (x.1, x.2))
    (hN : IsOpen N) (hNsc : IsSimplyConnected N) (hA : IsSimplyConnected A) (hb : b ∈ A)
    (hU₁ : U₁ = N ∪ e₁ '' (univ ×ˢ Ioo a₁ b₁)) (hU₂ : U₂ = N ∪ e₂ '' (univ ×ˢ Ioo a₂ b₂))
    (hN₁ : N ∩ e₁ '' (univ ×ˢ Ioo a₁ b₁) = e₁ '' (A ×ˢ Ioo a₁ b₁))
    (hN₂ : N ∩ e₂ '' (univ ×ˢ Ioo a₂ b₂) = e₂ '' (A ×ˢ Ioo a₂ b₂))
    (hinter : U₁ ∩ U₂ = N ∪ e₁ '' (univ ×ˢ Ioo a₁ c₁) ∪ e₁ '' (univ ×ˢ Ioo d₁ b₁))
    (hplus : ∀ q : F, ∀ s ∈ Ioo a₁ c₁, s ∈ Ioo a₂ b₂ ∧ e₁ (q, s) = e₂ (q, s))
    (G : F ≃ₜ F) (hGb : G b = b)
    (hminus : ∀ q : F, ∀ s ∈ Ioo d₁ b₁, s - κ ∈ Ioo a₂ b₂ ∧ e₁ (q, s) = e₂ (G q, s - κ))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a₁ c₁) :
    IsPathConnected (U₁ ∪ U₂) ∧
      ∃ (hx₀ : e₁ (b, s₀) ∈ U₁ ∪ U₂)
        (π : FundamentalGroup F b →* FundamentalGroup ↥(U₁ ∪ U₂) ⟨e₁ (b, s₀), hx₀⟩),
        (∀ (l : Path b b)
            (γ : Path (⟨e₁ (b, s₀), hx₀⟩ : ↥(U₁ ∪ U₂)) ⟨e₁ (b, s₀), hx₀⟩),
            (∀ t, (γ t : P) = e₁ (l t, s₀)) →
              π (fromPath (Path.Homotopic.Quotient.mk l)) =
                fromPath (Path.Homotopic.Quotient.mk γ)) ∧
          Function.Surjective π ∧
          π.ker = Subgroup.normalClosure
            {g | ∃ l : Path b b, g = (fromPath (Path.Homotopic.Quotient.mk l))⁻¹ *
              fromPath (Path.Homotopic.Quotient.mk
                ((l.map G.continuous).cast hGb.symm hGb.symm))} := by
  -- the intervals
  have hsubp : Ioo a₁ c₁ ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo_right (by linarith)
  have hsubm : Ioo d₁ b₁ ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo_left (by linarith)
  have hs₁ : (d₁ + b₁) / 2 ∈ Ioo d₁ b₁ := ⟨by linarith, by linarith⟩
  have : ContractibleSpace ↥(Ioo a₁ b₁) :=
    (convex_Ioo a₁ b₁).contractibleSpace ⟨s₀, hsubp hs₀⟩
  have : ContractibleSpace ↥(Ioo a₂ b₂) :=
    (convex_Ioo a₂ b₂).contractibleSpace ⟨s₀, (hplus b s₀ hs₀).1⟩
  have : ContractibleSpace ↥(Ioo a₁ c₁) := (convex_Ioo a₁ c₁).contractibleSpace ⟨s₀, hs₀⟩
  have : ContractibleSpace ↥(Ioo d₁ b₁) :=
    (convex_Ioo d₁ b₁).contractibleSpace ⟨(d₁ + b₁) / 2, hs₁⟩
  -- the two strips of the intersection
  have hεp : IsOpenEmbedding fun x : F × Ioo a₁ c₁ => e₁ (x.1, x.2) :=
    he₁.comp (IsOpenEmbedding.id.prodMap
      (IsOpenEmbedding.inclusion hsubp (isOpen_Ioo.preimage continuous_subtype_val)))
  have hεm : IsOpenEmbedding fun x : F × Ioo d₁ b₁ => e₁ (x.1, x.2) :=
    he₁.comp (IsOpenEmbedding.id.prodMap
      (IsOpenEmbedding.inclusion hsubm (isOpen_Ioo.preimage continuous_subtype_val)))
  have hdisj : Disjoint (range fun x : F × Ioo a₁ c₁ => e₁ (x.1, x.2))
      (range fun x : F × Ioo d₁ b₁ => e₁ (x.1, x.2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨q, s⟩, rfl⟩ ⟨⟨q', s'⟩, h⟩
    have h1 := he₁.injective (a₁ := (q', ⟨s'.1, hsubm s'.2⟩)) (a₂ := (q, ⟨s.1, hsubp s.2⟩)) h
    have h2 : s'.1 = s.1 := congrArg (fun x : F × Ioo a₁ b₁ => (x.2 : ℝ)) h1
    have h3 := s.2.2
    have h4 := s'.2.1
    linarith
  -- images and ranges
  have himg : ∀ (e : F × ℝ → P) (a b : ℝ),
      e '' (univ ×ˢ Ioo a b) = range fun x : F × Ioo a b => e (x.1, x.2) := by
    intro e a b
    ext y
    constructor
    · rintro ⟨⟨q, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(q, ⟨t, ht⟩), rfl⟩
    · rintro ⟨⟨q, t⟩, rfl⟩
      exact ⟨(q, t.1), ⟨mem_univ _, t.2⟩, rfl⟩
  have hcap : ∀ (e : F × ℝ → P) (a' b' a b : ℝ), Ioo a' b' ⊆ Ioo a b →
      (Function.Injective fun x : F × Ioo a b => e (x.1, x.2)) →
      N ∩ e '' (univ ×ˢ Ioo a b) = e '' (A ×ˢ Ioo a b) →
      N ∩ (range fun x : F × Ioo a' b' => e (x.1, x.2)) =
        (fun x : F × Ioo a' b' => e (x.1, x.2)) '' (A ×ˢ univ) := by
    intro e a' b' a b hsub hinj hNe
    ext y
    constructor
    · rintro ⟨hyN, ⟨q, s⟩, rfl⟩
      have h1 : e (q, s.1) ∈ N ∩ e '' (univ ×ˢ Ioo a b) :=
        ⟨hyN, (q, s.1), ⟨mem_univ _, hsub s.2⟩, rfl⟩
      rw [hNe] at h1
      obtain ⟨⟨q', s'⟩, ⟨hq', hs'⟩, h2⟩ := h1
      have h3 := hinj (a₁ := (q', ⟨s', hs'⟩)) (a₂ := (q, ⟨s.1, hsub s.2⟩)) h2
      have h4 : q' = q := congrArg Prod.fst h3
      exact ⟨(q, s), ⟨h4 ▸ hq', mem_univ _⟩, rfl⟩
    · rintro ⟨⟨q, s⟩, ⟨hq, -⟩, rfl⟩
      have h1 : e (q, s.1) ∈ N ∩ e '' (univ ×ˢ Ioo a b) := by
        rw [hNe]
        exact ⟨(q, s.1), ⟨hq, hsub s.2⟩, rfl⟩
      exact ⟨h1.1, (q, s), rfl⟩
  have hinter' : U₁ ∩ U₂ = (N ∪ range fun x : F × Ioo a₁ c₁ => e₁ (x.1, x.2)) ∪
      (N ∪ range fun x : F × Ioo d₁ b₁ => e₁ (x.1, x.2)) := by
    rw [hinter, himg, himg, union_assoc, union_union_distrib_left]
  exact exists_slice_surjective_ker_eq_of_strips he₁ he₂ hεp hεm hN hNsc hA hb
    (hU₁.trans (by rw [himg])) (hU₂.trans (by rw [himg]))
    (hcap e₁ a₁ b₁ a₁ b₁ Subset.rfl he₁.injective hN₁)
    (hcap e₂ a₂ b₂ a₂ b₂ Subset.rfl he₂.injective hN₂)
    (hcap e₁ a₁ c₁ a₁ b₁ hsubp he₁.injective hN₁)
    (hcap e₁ d₁ b₁ a₁ b₁ hsubm he₁.injective hN₁) hinter' hdisj G hGb ⟨s₀, hs₀⟩
    ⟨(d₁ + b₁) / 2, hs₁⟩ ⟨s₀, hsubp hs₀⟩ ⟨(d₁ + b₁) / 2, hsubm hs₁⟩ ⟨s₀, (hplus b s₀ hs₀).1⟩
    ⟨(d₁ + b₁) / 2 - κ, (hminus b _ hs₁).1⟩ (fun _ => rfl) (fun q => (hplus q s₀ hs₀).2)
    (fun _ => rfl) (fun q => (hminus q _ hs₁).2)

/-- **The fundamental group of a closed-up product.**  Let `e₁` and `e₂` embed the products
`F × (a₁, b₁)` and `F × (a₂, b₂)` as open subsets `V₁`, `V₂` of a space, let `N` be an open simply
connected set with `N ∩ V_i = e_i (A × (a_i, b_i))` for a simply connected set `A`, and put
`U_i = N ∪ V_i`.  Suppose that `U₁ ∩ U₂` is the union of `N` and the two strips
`e₁ (F × (a₁, c₁))` and `e₁ (F × (d₁, b₁))` with `c₁ ≤ d₁`, that `e₁ (q, s) = e₂ (q, s)` on the
first strip and that `e₁ (q, s) = e₂ (G q, s - κ)` on the second, for a homeomorphism `G` of `F`
fixing a point `b` of `A`.  Then `U₁ ∪ U₂` is path-connected, and for a level `s₀` of the first
strip the slice `q ↦ e₁ (q, s₀)` induces a surjection from the fundamental group of `F` at `b`
onto that of `U₁ ∪ U₂` whose kernel is normally generated by the elements `[l]⁻¹ * [G ∘ l]`,
for `l` a loop at `b`. -/
theorem exists_surjective_ker_eq_of_closedProduct
    {P F : Type} [TopologicalSpace P] [TopologicalSpace F] [PathConnectedSpace F]
    {N U₁ U₂ : Set P} {A : Set F} {b : F}
    (e₁ e₂ : F × ℝ → P) {a₁ b₁ c₁ d₁ a₂ b₂ κ : ℝ}
    (hac : a₁ < c₁) (hcd : c₁ ≤ d₁) (hdb : d₁ < b₁)
    (he₁ : Topology.IsOpenEmbedding fun x : F × Ioo a₁ b₁ => e₁ (x.1, x.2))
    (he₂ : Topology.IsOpenEmbedding fun x : F × Ioo a₂ b₂ => e₂ (x.1, x.2))
    (hN : IsOpen N) (hNsc : IsSimplyConnected N) (hA : IsSimplyConnected A) (hb : b ∈ A)
    (hU₁ : U₁ = N ∪ e₁ '' (univ ×ˢ Ioo a₁ b₁)) (hU₂ : U₂ = N ∪ e₂ '' (univ ×ˢ Ioo a₂ b₂))
    (hN₁ : N ∩ e₁ '' (univ ×ˢ Ioo a₁ b₁) = e₁ '' (A ×ˢ Ioo a₁ b₁))
    (hN₂ : N ∩ e₂ '' (univ ×ˢ Ioo a₂ b₂) = e₂ '' (A ×ˢ Ioo a₂ b₂))
    (hinter : U₁ ∩ U₂ = N ∪ e₁ '' (univ ×ˢ Ioo a₁ c₁) ∪ e₁ '' (univ ×ˢ Ioo d₁ b₁))
    (hplus : ∀ q : F, ∀ s ∈ Ioo a₁ c₁, s ∈ Ioo a₂ b₂ ∧ e₁ (q, s) = e₂ (q, s))
    (G : F ≃ₜ F) (hGb : G b = b)
    (hminus : ∀ q : F, ∀ s ∈ Ioo d₁ b₁, s - κ ∈ Ioo a₂ b₂ ∧ e₁ (q, s) = e₂ (G q, s - κ))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a₁ c₁) :
    IsPathConnected (U₁ ∪ U₂) ∧
      ∃ (hx₀ : e₁ (b, s₀) ∈ U₁ ∪ U₂)
        (π : FundamentalGroup F b →* FundamentalGroup ↥(U₁ ∪ U₂) ⟨e₁ (b, s₀), hx₀⟩),
        Function.Surjective π ∧
          π.ker = Subgroup.normalClosure
            {g | ∃ l : Path b b, g = (fromPath (Path.Homotopic.Quotient.mk l))⁻¹ *
              fromPath (Path.Homotopic.Quotient.mk
                ((l.map G.continuous).cast hGb.symm hGb.symm))} := by
  obtain ⟨hpc, hx₀, π, -, hπ, hker⟩ := exists_slice_surjective_ker_eq_of_closedProduct e₁ e₂ hac
    hcd hdb he₁ he₂ hN hNsc hA hb hU₁ hU₂ hN₁ hN₂ hinter hplus G hGb hminus hs₀
  exact ⟨hpc, hx₀, π, hπ, hker⟩

end FundamentalGroup
