/-
The diagram of a link with two components joined.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SameSideDiagrams
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.NeckArcs

/-!
# The surface with a tube is placed for the joined link

Two components of a link are joined through a neck, and the surface of a diagram of the link gets a
tube through the neck.  Then the new surface is placed for the new link.

## Main results

* `FurtherNotions.KnotFloer.exists_isPlacedFor_of_isNeckSurface`.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff Real

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP FurtherProofs.RibbonDiagrams

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M N : Canon.ClosedOrientedManifold 3} {l : ℕ}
  {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}
  {n : ℕ} {P : LinkPointed (n + 1)} {comp : Fin (n + 1) → Fin (l + 1)} {m : Bool → Fin (n + 1)}
  {U : Set M.carrier} {e : P.D.Surface → M.carrier} {E : PointedDiagram}
  {f : OpenPartialHomeomorph P.D.Surface E.Surface} {d : Bool → ℂ → P.D.Surface}
  {ν : ℝ × Circle → E.Surface} {V : Set N.carrier} {e' : E.Surface → N.carrier}

/-- The ends of an arc are on its component. -/
theorem HasArc.mem {S : Type*} [TopologicalSpace S] {A W : Set N.carrier} {g : S → N.carrier}
    {C : Set S} {c : Fin l} {x y : N.carrier} (h : HasArc L' A W g C c x y) :
    x ∈ range (L'.toCircle c) ∧ y ∈ range (L'.toCircle c) := by
  obtain ⟨θ, θ', -, hx, hy, -⟩ := h
  exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩

/-- A component crosses where two arcs meet. -/
theorem HasArc.exists_crossing {S : Type*} [TopologicalSpace S] {A₁ A₂ W₁ W₂ : Set N.carrier}
    {g : S → N.carrier} {C₁ C₂ : Set S} {c : Fin l} {x y z : N.carrier}
    (h₁ : HasArc L' A₁ W₁ g C₁ c x y) (h₂ : HasArc L' A₂ W₂ g C₂ c y z) :
    ∃ θ : ℝ, L'.toCircle c (Circle.exp θ) = y ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      L'.toCircle c (Circle.exp (θ + u)) ∈ W₂ ∧ L'.toCircle c (Circle.exp (θ - u)) ∈ W₁ := by
  obtain ⟨θ, θ', hθ, -, hy, h₁, -⟩ := h₁
  obtain ⟨φ, φ', hφ, hy', -, h₂, -⟩ := h₂
  refine ⟨φ, hy', ?_⟩
  have h3 : Circle.exp φ = Circle.exp θ' := L'.injective_toCircle c (hy'.trans hy.symm)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hθ), Ioo_mem_nhdsGT (sub_pos.2 hφ)] with u hu hu'
  refine ⟨h₂ _ ⟨by linarith [hu'.1], by linarith [hu'.2]⟩, ?_⟩
  rw [Circle.exp_sub, h3, ← Circle.exp_sub]
  exact h₁ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The arcs of a placed diagram, with the order of the pairs along the components. -/
theorem exists_hasArc_of_isPlacedFor (hP : P.IsPlacedFor L comp U e) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), (∀ c, comp (σ c) = comp c) ∧ ∀ c,
      HasArc L (closure U) U e (⋃ j, range (P.D.lower j)) (comp c) (e (P.z c)) (e (P.w c)) ∧
        HasArc L Uᶜ (closure U)ᶜ e (⋃ j, range (P.D.upper j)) (comp c) (e (P.w c))
          (e (P.z (σ c))) := by
  obtain ⟨σ, hσ, hc, -⟩ := hP.exists_successor
  refine ⟨σ, hc, fun c => ⟨hP.lower_arc c, ?_⟩⟩
  obtain ⟨θ, θ', hθ, hz, hw, h⟩ := hσ c
  exact ⟨θ, θ', hθ, hw, hz, h⟩

/-- The centre of a ball is on no other component. -/
theorem IsLinkNeck.eq_of_apply_eq (h : IsLinkNeck i G b a L L') {c : Fin (l + 1)} {t : ℝ} {j : Bool}
    (ht : L c t = b j 0) : a j = c := by
  obtain ⟨s, hs, -⟩ := h.centre j
  exact (L.injective (hs.trans ht.symm)).1

/-- A component without the centres of the balls is connected. -/
theorem IsLinkNeck.isPreconnected_diff (h : IsLinkNeck i G b a L L') (c : Fin (l + 1)) :
    IsPreconnected (range (L c) \ range fun j => b j 0) := by
  have hc := (L.contMDiff c).continuous
  by_cases hca : ∃ j, a j = c
  · obtain ⟨j, rfl⟩ := hca
    obtain ⟨s, hs, -⟩ := h.centre j
    suffices h1 : range (L (a j)) \ (range fun j => b j 0) = L (a j) '' Ioo s (s + 2 * π) from
      h1 ▸ isPreconnected_Ioo.image _ hc.continuousOn
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      obtain ⟨r, hr, hrt⟩ := (L.periodic (a j)).exists_mem_Ico Real.two_pi_pos t s
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h2 => ht ⟨j, by rw [hrt, ← h2, hs]⟩, hr.2⟩, hrt.symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_range_self t, ?_⟩
      rintro ⟨j', hj'⟩
      obtain rfl := h.injective_component (h.eq_of_apply_eq hj'.symm)
      obtain ⟨-, n, hn⟩ := L.injective (hj'.symm.trans hs.symm)
      have h1 : (0 : ℝ) < n := by nlinarith [ht.1, Real.two_pi_pos]
      have h2 : (n : ℝ) < 1 := by nlinarith [ht.2, Real.two_pi_pos]
      have h3 : 0 < n := by exact_mod_cast h1
      have h4 : n < 1 := by exact_mod_cast h2
      omega
  · have h1 : Disjoint (range (L c)) (range fun j => b j 0) := by
      rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨j, hj⟩
      exact hca ⟨j, h.eq_of_apply_eq hj.symm⟩
    rw [h1.sdiff_eq_left]
    exact isPreconnected_range hc

/-- The new link meets the middle sphere in finitely many points. -/
theorem IsLinkNeck.finite_inter (h : IsLinkNeck i G b a L L') :
    (L'.carrier ∩ G '' ({0} ×ˢ univ)).Finite := by
  have h1 : {v : sphere (0 : E3) 1 | v.1 1 = 0 ∧ v.1 2 = 0}.Finite := by
    refine Finite.of_injOn (f := fun v : sphere (0 : E3) 1 => v.1 0) (t := {1, -1})
      (fun v hv => ?_) (fun v hv w hw e => ?_) (toFinite _)
    · have h2 := norm_eq_of_mem_sphere v
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hv.1, hv.2, Real.sqrt_eq_one] at h2
      simpa using h2
    · ext k
      fin_cases k
      exacts [e, hv.1.trans hw.1.symm, hv.2.trans hw.2.symm]
  refine (h1.image fun v => G (0, v)).subset ?_
  rintro _ ⟨hx, ⟨t, v⟩, ⟨rfl, -⟩, rfl⟩
  exact ⟨v, (h.neck_mem_carrier_iff (by simp) v).1 hx, rfl⟩

section

variable (h : IsLinkNeck i G b a L L') (hP : P.IsPlacedFor L comp U e) (hm : ∀ j, comp (m j) = a j)
  (hflat : HasFlatFeet P U e b m) (hf : IsTube f d ν)
  (hd : d true 0 = P.w (m true) ∧ d false 0 = P.z (m false)) (hS : IsNeckSurface i G f ν U e V e')
include hP hf hd

/-- The surface with the tube has all marked points but two. -/
theorem mem_source_iff (c : Fin (n + 1)) :
    (P.w c ∈ f.source ↔ c ≠ m true) ∧ (P.z c ∈ f.source ↔ c ≠ m false) := by
  have h1 : ∀ x, x ∈ f.source ↔ x ≠ P.w (m true) ∧ x ≠ P.z (m false) := fun x => by
    rw [hf.source_eq, ← hd.1, ← hd.2]
    simp [and_comm]
  rw [h1, h1]
  exact ⟨⟨fun h2 e => h2.1 (e ▸ rfl), fun h2 => ⟨fun e => h2 (P.w_injective e), hP.w_ne_z _ _⟩⟩,
    fun h2 e => h2.2 (e ▸ rfl), fun h2 => ⟨(hP.w_ne_z _ _).symm, fun e => h2 (hP.z_injective e)⟩⟩

include h hflat hS

/-- **The arcs of the joined link**, with the order `σ` of the pairs along the components. -/
theorem exists_hasArcs (hm : ∀ j, comp (m j) = a j) {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : ∀ c, comp (σ c) = comp c)
    (harc : ∀ c, HasArc L (closure U) U e (⋃ j, range (P.D.lower j)) (comp c) (e (P.z c))
      (e (P.w c)) ∧ HasArc L Uᶜ (closure U)ᶜ e (⋃ j, range (P.D.upper j)) (comp c) (e (P.w c))
        (e (P.z (σ c))))
    (hlo : (range fun i => range (E.lower i)) = (range fun i => range (f ∘ P.D.lower i)))
    (hup : (range fun i => range (E.upper i)) = (range fun i => range (f ∘ P.D.upper i)))
    (hE : MOV.IsPlaced E L'.carrier V e') {c : Fin (n + 1)} (hc : c ≠ m true) :
    ∃ j, HasArc L' (closure V) V e' (⋃ j, range (E.lower j)) j
        (e' (f (P.z (Equiv.swap (m true) (m false) c)))) (e' (f (P.w c))) ∧
      HasArc L' Vᶜ (closure V)ᶜ e' (⋃ j, range (E.upper j)) j (e' (f (P.w c)))
        (e' (f (P.z (Equiv.swap (m false) (σ (m true)) (σ c))))) := by
  obtain ⟨k, hk⟩ := h.exists_smoothInverse
  have hcen : ∀ j, e (d j 0) = b j 0 := by
    rintro (_ | _)
    exacts [hd.2 ▸ hflat.apply_z, hd.1 ▸ hflat.apply_w]
  have hcenL : ∀ j, e (d j 0) ∈ L.carrier := fun j =>
    hcen j ▸ (h.ball_mem_link j 0 (mem_ball_self one_pos)).2 ⟨rfl, rfl⟩
  -- the circles are away from the balls
  have hClo : ∀ j, d j 0 ∉ ⋃ m, range (P.D.lower m) := fun j hj => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hj
    exact disjoint_left.1 (MOV.disjoint_of_null (hP.lower_null m) (s := {d j 0})
      (by simpa using hcenL j)) hm rfl
  have hCup : ∀ j, d j 0 ∉ ⋃ m, range (P.D.upper m) := fun j hj => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hj
    exact disjoint_left.1 (MOV.disjoint_of_null (hP.upper_null m) (s := {d j 0})
      (by simpa using hcenL j)) hm rfl
  have hunion : ∀ {γ : Fin P.D.d → Circle → P.D.Surface} {γ' : Fin E.d → Circle → E.Surface},
      (range fun i => range (γ' i)) = (range fun i => range (f ∘ γ i)) →
        ⋃ j, range (γ' j) = f '' ⋃ j, range (γ j) := fun {γ γ'} h1 => by
    rw [← sUnion_range, h1, sUnion_range, image_iUnion]
    simp only [range_comp]
  rw [hunion hlo, hunion hup]
  obtain ⟨ρ₁, hk₁⟩ := exists_isNeckSurfacePair h hP hflat hf hd hS hE.range_eq.le hk
    (isClosed_iUnion_of_finite fun m => (P.D.isClosed_circles m).1) hClo
  obtain ⟨ρ₂, hk₂⟩ := exists_isNeckSurfacePair h hP hflat hf hd hS hE.range_eq.le hk
    (isClosed_iUnion_of_finite fun m => (P.D.isClosed_circles m).2) hCup
  have hlow := hS.isNeckSide_lower h.toIsNeck hflat hE.range_eq.le
  have hupp := hS.isNeckSide_upper h.toIsNeck hflat
  have hinj := hP.isEmbedding.injective
  have hwz : ∀ c c', e (P.w c) ≠ e (P.z c') := fun c c' e => hP.w_ne_z c c' (hinj e)
  have hkw : ∀ c ≠ m true, k (e (P.w c)) = e' (f (P.w c)) := fun c hc =>
    hS.apply_inverse hk.2 ((mem_source_iff hP hf hd c).1.2 hc)
  have hkz : ∀ c ≠ m false, k (e (P.z c)) = e' (f (P.z c)) := fun c hc =>
    hS.apply_inverse hk.2 ((mem_source_iff hP hf hd c).2.2 hc)
  have haa : a true ≠ a false := h.injective_component.ne (by simp)
  have hmm : m true ≠ m false := fun e => haa (by rw [← hm, ← hm, e])
  have hmark := hP.mark_mem_closure_sdiff
  have hbU : ∀ j, b j 0 ∈ closure U ∧ b j 0 ∉ U := fun j => hcen j ▸ hmark _
  -- an arc between other points misses the centres
  have hne : ∀ c ≠ m true, ∀ c' ≠ m false, ∀ j, e (P.w c) ≠ b j 0 ∧ e (P.z c') ≠ b j 0 := by
    rintro c hc c' hc' (_ | _)
    · exact ⟨hflat.apply_z ▸ hwz _ _, hflat.apply_z ▸ fun e => hc' (hP.z_injective (hinj e))⟩
    · exact ⟨hflat.apply_w ▸ fun e => hc (P.w_injective (hinj e)), hflat.apply_w ▸ (hwz _ _).symm⟩
  have hlo' : ∃ j, HasArc L' (closure V) V e' (f '' ⋃ j, range (P.D.lower j)) j
      (e' (f (P.z (Equiv.swap (m true) (m false) c)))) (e' (f (P.w c))) := by
    by_cases hc' : c = m false
    · subst hc'
      rw [Equiv.swap_apply_right, ← hkz _ hmm, ← hkw _ hc]
      exact hlow.exists_hasArc_join h hk₁ hE.isEmbedding (j := true)
        (hflat.apply_w ▸ hm true ▸ (harc (m true)).1) (hflat.apply_z ▸ hm false ▸ (harc _).1)
        (hmark _).2 (hne _ hc _ hmm true).2 (hbU _).2 (hne _ hc _ hmm false).1.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hc hc', ← hkz c hc', ← hkw c hc]
      exact hlow.exists_hasArc h hk₁ hE.isEmbedding (harc c).1 (hmark _).2 (hwz c c).symm
        fun j => ⟨(hbU j).2, (hne c hc c hc' j).2, (hne c hc c hc' j).1⟩
  have hup' : ∃ j, HasArc L' Vᶜ (closure V)ᶜ e' (f '' ⋃ j, range (P.D.upper j)) j (e' (f (P.w c)))
      (e' (f (P.z (Equiv.swap (m false) (σ (m true)) (σ c))))) := by
    by_cases hc' : σ c = m false
    · have hσm : σ (m true) ≠ m false := fun e => hc (σ.injective (hc'.trans e.symm))
      have hca : comp c = a false := by rw [← hσ, hc', hm]
      rw [hc', Equiv.swap_apply_left, ← hkz _ hσm, ← hkw _ hc]
      exact hupp.exists_hasArc_join h hk₂ hE.isEmbedding (j := false)
        (hflat.apply_z ▸ hca ▸ hc' ▸ (harc c).2) (hflat.apply_w ▸ hm true ▸ (harc (m true)).2)
        (fun h1 => h1 (hmark _).1) (hne c hc _ hσm _).1 (fun h1 => h1 (hbU _).1)
        (hne c hc _ hσm _).2.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hc' (σ.injective.ne hc), ← hkz _ hc', ← hkw c hc]
      exact hupp.exists_hasArc h hk₂ hE.isEmbedding (harc c).2 (fun h1 => h1 (hmark _).1) (hwz c _)
        fun j => ⟨fun h1 => h1 (hbU j).1, (hne c hc _ hc' j).1, (hne c hc _ hc' j).2⟩
  obtain ⟨j, hj⟩ := hlo'
  obtain ⟨j', hj'⟩ := hup'
  obtain rfl : j = j' := by_contra fun h1 =>
    disjoint_left.1 (L'.pairwise_disjoint_range_toCircle h1) hj.mem.2 hj'.mem.1
  exact ⟨j, hj, hj'⟩

/-- The surface with the tube meets the joined link at the marked points. -/
theorem exists_mark (hV : MOV.IsSide V) (hE : MOV.IsPlaced E L'.carrier V e') {x : N.carrier}
    (hx : x ∈ L'.carrier) (hxV : x ∈ frontier V) :
    ∃ y ∈ range P.w ∪ range P.z, y ∈ f.source ∧ e' (f y) = x := by
  have hlow := hS.isNeckSide_lower h.toIsNeck hflat hE.range_eq.le
  have hupp := hS.isNeckSide_upper h.toIsNeck hflat
  rw [(isOpen_of_isSide hV).frontier_eq] at hxV
  have hx1 : x ∉ G '' ({0} ×ˢ univ) := by
    rintro ⟨⟨t, v⟩, ⟨rfl, -⟩, rfl⟩
    have h1 := (h.neck_mem_carrier_iff (by simp) v).1 hx
    have h2 := norm_eq_of_mem_sphere v
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, h1.1, h1.2, Real.sqrt_eq_one] at h2
    rcases lt_trichotomy (v.1 0) 0 with h0 | h0 | h0
    · exact hxV.2 (hlow.middle_mem v (by linarith))
    · simp [h0] at h2
    · exact hupp.middle_mem v (by linarith) hxV.1
  have h1 : i x ∈ L.carrier ∩ frontier U := by
    refine ⟨(h.mem_carrier_iff hx1).1 hx, ?_⟩
    rw [(isOpen_of_isSide hP.isSide).frontier_eq]
    exact ⟨by_contra fun h2 => hupp.mem_interior x hx1 h2 hxV.1,
      fun h2 => hxV.2 (hlow.mem_interior x hx1 h2)⟩
  rw [hP.inter_eq] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  obtain ⟨k, hk⟩ := h.exists_smoothInverse
  have hys : y ∈ f.source := by
    rw [hf.source_eq]
    rintro ⟨j, rfl⟩
    refine (hk.2 x hx1).1 ⟨j, hyx ▸ ?_⟩
    cases j
    exacts [((congrArg e hd.2).trans hflat.apply_z).symm,
      ((congrArg e hd.1).trans hflat.apply_w).symm]
  exact ⟨y, hy, hys, by rw [← hS.apply_inverse hk.2 hys, hyx, (hk.2 x hx1).2]⟩

end

/-- The components of the joined link are those of the link, perhaps with some of them united, and
the points of the surface stay on their components. -/
theorem exists_component (h : IsLinkNeck i G b a L L') (hS : IsNeckSurface i G f ν U e V e') :
    ∃ q : Fin (l + 1) → Fin l, Surjective q ∧ ∀ c, ∀ x ∈ f.source, e x ∈ range (L.toCircle c) →
      e' (f x) ∈ range (L'.toCircle (q c)) := by
  obtain ⟨k, hk⟩ := h.exists_smoothInverse
  have key (c : Fin (l + 1)) (j : Fin l) {x : M.carrier}
      (hx : x ∈ range (L c) \ range fun j => b j 0) (hxj : k x ∈ range (L' j)) :
      k '' (range (L c) \ range fun j => b j 0) ⊆ range (L' j) := by
    refine subset_range_of_isPreconnected ((h.isPreconnected_diff c).image k fun x hx =>
      (hk.1 x hx.2).1.continuousAt.continuousWithinAt) (image_subset_iff.2 fun x hx => ?_)
      ⟨_, hx, rfl⟩ hxj
    exact (h.mem_carrier_iff (hk.1 x hx.2).2.1).2
      ((hk.1 x hx.2).2.2.symm ▸ mem_iUnion.2 ⟨c, hx.1⟩)
  have hex (c : Fin (l + 1)) : ∃ j, k '' (range (L c) \ range fun j => b j 0) ⊆ range (L' j) := by
    obtain ⟨x, hx⟩ := ((L.infinite_range c).sdiff (finite_range fun j => b j 0)).nonempty
    obtain ⟨j, hj⟩ := mem_iUnion.1 <| (h.mem_carrier_iff (hk.1 x hx.2).2.1).2
      ((hk.1 x hx.2).2.2.symm ▸ mem_iUnion.2 ⟨c, hx.1⟩)
    exact ⟨j, key c j hx hj⟩
  choose q hq using hex
  refine ⟨q, fun j => ?_, fun c x hx hxc => ?_⟩
  · obtain ⟨_, ⟨s, rfl⟩, hs⟩ := ((L'.infinite_range j).sdiff h.finite_inter).nonempty
    have hjs : L' j s ∈ L'.carrier := mem_iUnion.2 ⟨j, mem_range_self s⟩
    replace hs : L' j s ∉ G '' ({0} ×ˢ univ) := fun h1 => hs ⟨hjs, h1⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 ((h.mem_carrier_iff hs).1 hjs)
    obtain ⟨t, ht⟩ := hq c ⟨_, ⟨hc, (hk.2 _ hs).1⟩, (hk.2 _ hs).2⟩
    exact ⟨c, (L'.injective ht).1⟩
  · rw [L.range_toCircle] at hxc
    rw [L'.range_toCircle, ← hS.apply_inverse hk.2 hx]
    have h1 := hS.apply_source x hx
    exact hq c ⟨_, ⟨hxc, h1.2 ▸ (hk.2 _ h1.1).1⟩, rfl⟩

/-- **The diagram with the tube is placed for the joined link.**  The tube joins the basepoint of
the pair `m true` and the further point of the pair `m false`; the other two points of these pairs
become a pair.  Here `g` numbers the pairs other than `m true`. -/
theorem exists_isPlacedFor_of_isNeckSurface (h : IsLinkNeck i G b a L L')
    (hP : P.IsPlacedFor L comp U e) (hm : ∀ j, comp (m j) = a j) (hflat : HasFlatFeet P U e b m)
    (hf : IsTube f d ν) (hd : d true 0 = P.w (m true) ∧ d false 0 = P.z (m false))
    (hlo : (range fun i => range (E.lower i)) = (range fun i => range (f ∘ P.D.lower i)))
    (hup : (range fun i => range (E.upper i)) = (range fun i => range (f ∘ P.D.upper i)))
    (hw : range E.w = f '' (range P.w \ {P.w (m true)})) (hV : MOV.IsSide V)
    (hE : MOV.IsPlaced E L'.carrier V e') (hS : IsNeckSurface i G f ν U e V e')
    {g : Fin n → Fin (n + 1)} (hg : Injective g) (hgm : ∀ j, g j ≠ m true) :
    ∃ (h₁ : Injective fun j => f (P.w (g j))) (h₂ : range (fun j => f (P.w (g j))) = range E.w)
      (q : Fin (l + 1) → Fin l), Surjective q ∧ q (a true) = q (a false) ∧
        (⟨E, fun j => f (P.w (g j)), fun j => f (P.z (Equiv.swap (m true) (m false) (g j))), h₁,
          h₂⟩ : LinkPointed n).IsPlacedFor L' (fun j => q (comp (g j))) V e' := by
  have hsrc := mem_source_iff hP hf hd
  have haa : a true ≠ a false := h.injective_component.ne (by simp)
  have hmm : m true ≠ m false := fun e => haa (by rw [← hm, ← hm, e])
  obtain ⟨σ, hσ, harc⟩ := exists_hasArc_of_isPlacedFor hP
  have harcs := fun (c : Fin (n + 1)) (hc : c ≠ m true) =>
    exists_hasArcs h hP hflat hf hd hS hm hσ harc hlo hup hE hc
  have : Nonempty (Fin l) := (harcs _ hmm.symm).nonempty
  choose! κ hκ using harcs
  set τ := Equiv.swap (m true) (m false)
  have hτ : ∀ c ≠ m true, τ c ≠ m false := fun c hc h1 =>
    hc ((Equiv.swap_apply_eq_iff.1 h1).trans (Equiv.swap_apply_right _ _))
  have heq : ∀ {j j' x}, x ∈ range (L'.toCircle j) → x ∈ range (L'.toCircle j') → j = j' :=
    fun hx hx' => by_contra fun h1 =>
      disjoint_left.1 (L'.pairwise_disjoint_range_toCircle h1) hx hx'
  obtain ⟨q, hq, hqe⟩ := exists_component h hS
  have hqκ : ∀ c ≠ m true, q (comp c) = κ c := fun c hc =>
    heq (hqe _ _ ((hsrc c).1.2 hc) (HasArc.mem (hP.lower_arc c)).2) (hκ c hc).1.mem.2
  have hqa : q (a true) = q (a false) := by
    have h1 := (hκ _ hmm.symm).1.mem.1
    rw [Equiv.swap_apply_right] at h1
    rw [← hm, ← hm, hqκ _ hmm.symm]
    exact heq (hqe _ _ ((hsrc _).2.2 hmm) (HasArc.mem (hP.lower_arc _)).1) h1
  have hsu' : ∀ c ≠ m true, ∃ j, g j = c := fun c hc => by
    choose u hu using fun j => Fin.exists_succAbove_eq (hgm j)
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
    obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 fun j j' (e : u j = u j') =>
      hg (by rw [← hu j, e, hu])) c
    exact ⟨j, (hu j).symm⟩
  have h₁ : Injective fun j => f (P.w (g j)) := fun j j' e =>
    hg (P.w_injective (f.injOn ((hsrc _).1.2 (hgm j)) ((hsrc _).1.2 (hgm j')) e))
  have h₂ : range (fun j => f (P.w (g j))) = range E.w := by
    rw [hw]
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨mem_range_self _, fun h1 => hgm j (P.w_injective h1)⟩, rfl⟩
    · rintro ⟨_, ⟨⟨c, rfl⟩, hc⟩, rfl⟩
      obtain ⟨j, rfl⟩ := hsu' c fun h1 => hc (h1 ▸ rfl)
      exact ⟨j, rfl⟩
  have h₃ : f '' (range P.z \ {P.z (m false)}) ⊆ range fun j => f (P.z (τ (g j))) := by
    rintro _ ⟨_, ⟨⟨c, rfl⟩, hc⟩, rfl⟩
    obtain ⟨j, hj⟩ := hsu' (τ c) fun h1 => hc <| by
      rw [(Equiv.swap_apply_eq_iff.1 h1).trans (Equiv.swap_apply_left _ _)]
      rfl
    exact ⟨j, by simp only [hj, τ, Equiv.swap_apply_self]⟩
  refine ⟨h₁, h₂, q, hq, hqa, ?_⟩
  rw [show (fun j => q (comp (g j))) = fun j => κ (g j) from funext fun j => hqκ _ (hgm j)]
  refine
    { toIsPlaced := hE
      isSide := hV
      crossesOut := fun j => ?_
      crossesIn := fun j => ?_
      inter_eq := ?_
      z_injective := fun j j' e => hg ((Equiv.swap _ _).injective
        (hP.z_injective (f.injOn ((hsrc _).2.2 (hτ _ (hgm j))) ((hsrc _).2.2 (hτ _ (hgm j'))) e)))
      lower_arc := fun j => (hκ _ (hgm j)).1
      upper_arc := fun j => ?_ }
  · exact (hκ _ (hgm j)).1.exists_crossing (hκ _ (hgm j)).2
  · -- the upper arc that ends at the further point
    obtain ⟨c, hc⟩ : ∃ c, Equiv.swap (m false) (σ (m true)) (σ c) = τ (g j) :=
      ⟨σ.symm (Equiv.swap (m false) (σ (m true)) (τ (g j))), by simp⟩
    have hcm : c ≠ m true := fun h1 => hτ _ (hgm j) (hc ▸ h1 ▸ Equiv.swap_apply_right _ _)
    have h1 := (hκ c hcm).2
    rw [hc] at h1
    have h2 := heq h1.mem.2 (hκ _ (hgm j)).1.mem.1
    exact (h2 ▸ h1).exists_crossing (hκ _ (hgm j)).1
  · have hL : ∀ m, range (L'.toCircle m) ⊆ L'.carrier := fun m =>
      L'.range_toCircle m ▸ subset_iUnion (fun m => range (L' m)) m
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨y, hy, hys, rfl⟩ := exists_mark h hP hflat hf hd hS hV hE hx.1 hx.2
      refine mem_image_of_mem e' (hy.imp ?_ ?_) <;> rintro ⟨c, rfl⟩
      · exact (h₂.trans hw).ge ⟨_, ⟨mem_range_self c, fun h1 =>
          (hsrc c).1.1 hys (P.w_injective h1)⟩, rfl⟩
      · exact h₃ ⟨_, ⟨mem_range_self c, fun h1 => (hsrc c).2.1 hys (hP.z_injective h1)⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, hE.range_eq.le (mem_range_self y)⟩
      rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [hL _ (hκ _ (hgm j)).1.mem.2, hL _ (hκ _ (hgm j)).1.mem.1]
  · obtain ⟨θ, θ', hθ, hx, hy, h'⟩ := (hκ _ (hgm j)).2
    refine ⟨θ, θ', hθ, ?_, hx, h'⟩
    rw [hy]
    refine mem_image_of_mem e' (h₃ ⟨_, ⟨mem_range_self _, fun h1 => ?_⟩, rfl⟩)
    have h2 := (hP.z_injective h1).trans (Equiv.swap_apply_right _ (σ (m true))).symm
    exact hgm j (σ.injective ((Equiv.swap _ _).injective h2))

end FurtherNotions.KnotFloer
