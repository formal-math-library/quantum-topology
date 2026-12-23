/-
Classes of paths are products of classes of paths in the members of a finite closed cover.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Links2.LocalSystem.PathInduction

/-!
# Induction on classes of paths along closed pieces

Let a semilocally simply connected space be the union of finitely many closed sets which are locally
path-connected.  Then each path is, up to homotopy, a composite of paths in these sets.  No open
neighbourhoods which retract onto the sets are needed.

## Main result

* `SemilocallySimplyConnected.pathClass_induction`
-/

open Set Topology

/-- A property of homotopy classes of paths which is stable under composition and holds for the
paths inside the closed pieces holds for all classes. -/
theorem SemilocallySimplyConnected.pathClass_induction {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (hX : SemilocallySimplyConnected X) {A : ι → Set X} (hA : ∀ i, IsClosed (A i))
    (hcov : ∀ x, ∃ i, x ∈ A i) (hloc : ∀ i, LocallyPathConnectedSpace (A i))
    {P : ∀ ⦃x y : X⦄, Path.Homotopic.Quotient x y → Prop}
    (trans : ∀ ⦃x y z : X⦄ (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      P p → P q → P (p.trans q))
    (small : ∀ i ⦃x y : X⦄ (γ : Path x y), (∀ t, γ t ∈ A i) → P (.mk γ))
    ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y) : P p := by
  have h (x : X) : ∃ U V : Set X, IsRelSimplyConnected U ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∃ i, ∃ γ : Path y x, ∀ t, γ t ∈ U ∩ A i := by
    obtain ⟨U, hU, hUs⟩ := hX x
    -- near `x` each piece through `x` is joined to it
    have hi (i : ι) : ∃ N ∈ 𝓝 x, ∀ y ∈ N, y ∈ A i → ∃ γ : Path y x, ∀ t, γ t ∈ U ∩ A i := by
      by_cases hx : x ∈ A i
      · have hN := pathComponentIn_mem_nhds (x := (⟨x, hx⟩ : A i)) (F := Subtype.val ⁻¹' U)
          (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
        obtain ⟨N, hN, hNs⟩ := mem_nhds_subtype _ _ _ |>.1 hN
        refine ⟨N, hN, fun y hy hyA => ?_⟩
        obtain ⟨γ, hγ⟩ := hNs (a := ⟨y, hyA⟩) hy
        exact ⟨γ.symm.map continuous_subtype_val, fun t => ⟨hγ _, (γ.symm t).2⟩⟩
      · exact ⟨(A i)ᶜ, (hA i).isOpen_compl.mem_nhds hx, fun y hy hyA => absurd hyA hy⟩
    choose N hN hNj using hi
    obtain ⟨V, hVs, hV, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem hU (Filter.iInter_mem.2 hN))
    refine ⟨U, V, hUs, hV, hxV, hVs.trans inter_subset_left, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := hcov y
    exact ⟨i, hNj i y (mem_iInter.1 (hVs hy).2 i) hi⟩
  choose U V hU hV hxV hVU hj using h
  refine Published2.LocalSystem.pathClass_induction hV (fun x => ⟨x, hxV x⟩) trans
    (fun x a b γ hγ => ?_) p
  obtain ⟨i, α, hα⟩ := hj x a (by simpa using hγ 0)
  obtain ⟨j, β, hβ⟩ := hj x b (by simpa using hγ 1)
  have h : γ.Homotopic (α.trans β.symm) := hU x _ _ (fun t => hVU x (hγ t)) fun t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [(hα _).1, (hβ _).1]
  rw [Path.Homotopic.Quotient.eq.2 h, Path.Homotopic.Quotient.mk_trans]
  exact trans _ _ (small i α fun t => (hα t).2) (small j β.symm fun t => (hβ _).2)
