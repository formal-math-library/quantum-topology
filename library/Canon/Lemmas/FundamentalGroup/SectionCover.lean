/-
Simple connectedness of a space over a simply connected one.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FramedCover
import Canon.Lemmas.FundamentalGroup.Product

/-!
# A space over a simply connected space, with a section

Let `p : W → S` be a map to a simply connected space that has a section, and cover `S` by open sets.
If the parts of `W` over these sets are path connected and their loops die in `W`, and if the fibres
over the points that lie in two of the sets are path connected, then `W` is simply connected. Where
`W` is a product, it is enough that the loops of one fibre die.

## Main results

* `SimplyConnectedSpace.of_section_of_cover`: the theorem.
* `FundamentalGroup.map_eq_one_of_graph`: the loops of a product.
* `FundamentalGroup.homotopic_refl_of_section`: the loops of a set that is parametrised by a space.
-/

open Set
open Path.Homotopic.Quotient renaming mk → qmk

variable {W S ι : Type*} [TopologicalSpace W] [TopologicalSpace S]

/-- Two paths are homotopic, if the first followed by the reverse of the second is a null-homotopic
loop. -/
theorem Path.Homotopic.of_trans_symm {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}
    (h : (p.trans q.symm).Homotopic (Path.refl a)) : p.Homotopic q := by
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  have := congrArg (fun r => r.trans (qmk q)) h
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans] using this

/-- **A space over a simply connected space, with a section**, is simply connected, if the loops die
over the members of an open cover and the fibres over the overlaps are path connected. -/
theorem SimplyConnectedSpace.of_section_of_cover [SimplyConnectedSpace S] {p : W → S}
    (hp : Continuous p) {σ : S → W} (hσ : Continuous σ) (hpσ : ∀ s, p (σ s) = s) {C : ι → Set S}
    (hC : ∀ i, IsOpen (C i)) (hcov : ∀ s, ∃ i, s ∈ C i) (hc : ∀ i, IsPathConnected (p ⁻¹' C i))
    (hloop : ∀ i (x : W) (γ : Path x x), (∀ t, p (γ t) ∈ C i) → γ.Homotopic (Path.refl x))
    (hfib : ∀ i j, i ≠ j → ∀ s ∈ C i, s ∈ C j → IsPathConnected (p ⁻¹' {s})) :
    SimplyConnectedSpace W := by
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  -- two paths over one member of the cover
  have htrans {A : Set W} {x y z : W} {q : Path x y} {r : Path y z} (hq : ∀ t, q t ∈ A)
      (hr : ∀ t, r t ∈ A) (t) : q.trans r t ∈ A :=
    (range_subset_iff.1 (Path.trans_range q r ▸
      union_subset (range_subset_iff.2 hq) (range_subset_iff.2 hr))) t
  have hpath (i) {x y : W} {q r : Path x y} (hq : ∀ t, q t ∈ p ⁻¹' C i)
      (hr : ∀ t, r t ∈ p ⁻¹' C i) : qmk q = qmk r :=
    Path.Homotopic.Quotient.eq.2 (.of_trans_symm (hloop i x _ (htrans hq fun t => hr _)))
  -- the standard classes
  let c (s : S) : Path s₀ s := PathConnectedSpace.somePath s₀ s
  have hj (i) (x : W) (hx : p x ∈ C i) : JoinedIn (p ⁻¹' C i) (σ (p x)) x :=
    (hc i).joinedIn _ (by rwa [mem_preimage, hpσ]) _ hx
  let L (i) (x : W) (hx : x ∈ p ⁻¹' C i) : Path.Homotopic.Quotient (σ s₀) x :=
    (qmk ((c (p x)).map hσ)).trans (qmk (hj i x hx).somePath)
  have hL : ∀ i j x (hi : x ∈ p ⁻¹' C i) (hj : x ∈ p ⁻¹' C j), L i x hi = L j x hj := by
    intro i j x hi hj'
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have m : JoinedIn (p ⁻¹' {p x}) (σ (p x)) x :=
      (hfib i j hij _ hi hj').joinedIn _ (hpσ _) _ rfl
    have hm : ∀ t, p (m.somePath t) = p x := m.somePath_mem
    refine congrArg (Path.Homotopic.Quotient.trans _) ((hpath i (hj i x hi).somePath_mem
      (r := m.somePath) fun t => ?_).trans (hpath j (fun t => ?_) (hj j x hj').somePath_mem))
    · rwa [mem_preimage, hm]
    · rwa [mem_preimage, hm]
  have hstep : ∀ i a b (ha : a ∈ p ⁻¹' C i) (hb : b ∈ p ⁻¹' C i) (r : Path a b),
      range r ⊆ p ⁻¹' C i → (L i a ha).trans (qmk r) = L i b hb := by
    intro i a b ha hb r hr
    have hr' : ∀ t, r t ∈ p ⁻¹' C i := range_subset_iff.1 hr
    have h1 : (qmk (hj i a ha).somePath).trans (qmk r) =
        (qmk ((r.map hp).map hσ)).trans (qmk (hj i b hb).somePath) := by
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
      refine hpath i (htrans (hj i a ha).somePath_mem hr') (htrans (fun t => ?_)
        (hj i b hb).somePath_mem)
      rw [mem_preimage, Path.map_coe, Function.comp_apply, hpσ]
      exact hr' t
    have h2 : (qmk ((c (p a)).map hσ)).trans (qmk ((r.map hp).map hσ)) =
        qmk ((c (p b)).map hσ) := by
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
      exact Path.Homotopic.Quotient.eq.2
        ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨σ, hσ⟩)
    simp only [L]
    rw [Path.Homotopic.Quotient.trans_assoc, h1, ← Path.Homotopic.Quotient.trans_assoc, h2]
  have hall {a b : W} (γ : Path a b) {i j} (ha : a ∈ p ⁻¹' C i) (hb : b ∈ p ⁻¹' C j) :
      (L i a ha).trans (qmk γ) = L j b hb := by
    have := FramedCover.IsFrame.between_mem (L := L) hstep (fun i => (hC i).preimage hp) ⊥
      (fun i j x hi hj => by rw [hL i j x hi hj, FramedCover.between_self]; rfl) γ
      (fun t => hcov _) ha hb
    rw [← FramedCover.toPath_between_trans ((L i a ha).trans (qmk γ)) (L j b hb),
      Subgroup.mem_bot.1 this]
    exact Path.Homotopic.Quotient.refl_trans _
  refine simply_connected_iff_paths_homotopic'.2 ⟨⟨⟨σ s₀⟩, fun x y => ?_⟩, fun {x y} q r => ?_⟩
  · have h (z : W) : Joined (σ s₀) z := by
      obtain ⟨i, hi⟩ := hcov (p z)
      exact ⟨((c (p z)).map hσ).trans (hj i z hi).somePath⟩
    exact (h x).symm.trans (h y)
  · obtain ⟨i, hi⟩ := hcov (p x)
    obtain ⟨j, hj⟩ := hcov (p y)
    have := (hall q hi hj).trans (hall r hi hj).symm
    rw [← Path.Homotopic.Quotient.eq, ← Path.Homotopic.Quotient.symm_trans_trans (L i x hi) (qmk q),
      this, Path.Homotopic.Quotient.symm_trans_trans]

namespace FundamentalGroup

/-- **A map on a product** is trivial on all loops, if it is so on those of one leaf and on those of
one graph over the second factor. -/
theorem map_eq_one_of_graph {F D W : Type*} [TopologicalSpace F] [TopologicalSpace D]
    [TopologicalSpace W] [PathConnectedSpace F] [PathConnectedSpace D] (k : C(F × D, W))
    (u : C(D, F)) (d : D) (hF : ∀ g, map (k.comp (sliceLeft d)) (u d) g = 1)
    (hu : ∀ g, map (k.comp (u.prodMk (ContinuousMap.id D))) d g = 1) (z : F × D)
    (g : FundamentalGroup (F × D) z) : map k z g = 1 := by
  suffices H : ∀ g, map k (u d, d) g = 1 by
    let p : Path (u d, d) z := PathConnectedSpace.somePath _ z
    obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective g
    rw [map_fundamentalGroupMulEquivOfPath, H, map_one]
  intro g
  let l : FundamentalGroup F (u d) →* FundamentalGroup (F × D) (u d, d) := map (sliceLeft d) (u d)
  let r : FundamentalGroup D d →* FundamentalGroup (F × D) (u d, d) :=
    map (u.prodMk (ContinuousMap.id D)) d
  have hl : ∀ a, prodMulEquiv (u d) d (l a) = (a, 1) := prodMulEquiv_map_inl (u d) d
  have hr : ∀ c, (prodMulEquiv (u d) d (r c)).2 = c := fun c => by
    induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
    rfl
  obtain ⟨a, c, rfl⟩ : ∃ a c, g = l a * r c := by
    refine ⟨(prodMulEquiv (u d) d g).1 *
      ((prodMulEquiv (u d) d (r (prodMulEquiv (u d) d g).2)).1)⁻¹, (prodMulEquiv (u d) d g).2,
      (prodMulEquiv (u d) d).injective ?_⟩
    rw [_root_.map_mul, hl]
    exact Prod.ext (inv_mul_cancel_right _ _).symm ((one_mul _).trans (hr _)).symm
  have h1 : map k (u d, d) (l a) = 1 := (map_comp_apply k (sliceLeft d) (u d) a).symm.trans (hF a)
  have h2 : map k (u d, d) (r c) = 1 :=
    (map_comp_apply k (u.prodMk (ContinuousMap.id D)) d c).symm.trans (hu c)
  rw [_root_.map_mul, h1, h2, one_mul]

/-- **Loops through a space.**  If a set is the image of a map with a section, and the map kills the
loops of its source, then the loops in the set are null-homotopic. -/
theorem homotopic_refl_of_section {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {S : Set W} (j : C(X, W)) (k : C(S, X)) (hjk : ∀ q, j (k q) = q)
    (h : ∀ x (g : FundamentalGroup X x), map j x g = 1) {x : W} (γ : Path x x) (hγ : ∀ t, γ t ∈ S) :
    γ.Homotopic (Path.refl x) := by
  have hx : x ∈ S := by simpa using hγ 0
  let δ : Path (⟨x, hx⟩ : S) ⟨x, hx⟩ := ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, by simp, by simp⟩
  have h1 := h _ (fromPath (Path.Homotopic.Quotient.mk (δ.map k.continuous)))
  have h2 : ((δ.map k.continuous).map j.continuous).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 h1
  have h3 : (δ.map k.continuous).map j.continuous = γ.cast (hjk _) (hjk _) := by
    ext t
    exact hjk _
  have h4 : ∀ {y} (hy : y = x), (γ.cast hy hy).Homotopic (Path.refl y) →
      γ.Homotopic (Path.refl x) := by
    rintro _ rfl h
    exact h
  exact h4 _ (h3 ▸ h2)

end FundamentalGroup
