import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Lemmas.Jacobi.Wheeling.FuseSum

/-!
# Diagrams with all legs on some of the sites

Let `e : T → S` be an injection of sets of sites. A diagram on the sites `S` all of whose legs
lie at sites `e t` is a diagram on the sites `T`. When each site `e t` has the kind of `t`, this
gives a linear map from the space of diagrams on `S` to the space of diagrams on `T`, which sends
the class of a diagram with a leg outside the range of `e` to zero. It is a left inverse of the
passage to the larger set of sites, and it carries link relators to link relators.

## Main definitions

* `Jacobi.TangleDiagram.restrictSites`: a diagram with all legs at sites `e t`, on the sites `T`.
* `Jacobi.TangleSpace.restrictSites`: the linear map between the spaces of diagrams.

## Main statements

* `Jacobi.TangleSpace.restrictSites_embedSites`: the left inverse property.
* `Jacobi.TangleSpace.restrictSites_mem_linkRelators`: link relators at `e p` go to link
  relators at `p`.
-/

noncomputable section

namespace Jacobi

open Function

namespace TangleDiagram

variable {S T : Type} {e : T → S}

/-- A diagram on the sites `S` all of whose legs lie at sites `e t`, for an injection `e : T → S`,
as a diagram on the sites `T`: the legs at `t` are the legs at `e t`, in their order. -/
def restrictSites (D : TangleDiagram S) (he : Injective e) (hD : ∀ l, ∃ t, l ∈ D.legs (e t)) :
    TangleDiagram T where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun t => D.legs (e t)
  legs_nodup := fun t => D.legs_nodup (e t)
  legs_disjoint := fun t t' htt' => D.legs_disjoint (e t) (e t') fun h => htt' (he h)
  legs_cover := hD
  linked_leg := D.linked_leg

/-- A leg at a site outside the range of `e` does not lie at a site `e t`. -/
theorem not_forall_exists_mem_legs_of_mem (D : TangleDiagram S) {s : S} (hs : ∀ t, e t ≠ s)
    {l : D.L} (hl : l ∈ D.legs s) : ¬ ∀ l, ∃ t, l ∈ D.legs (e t) := fun h => by
  obtain ⟨t, ht⟩ := h l
  exact D.legs_disjoint (e t) s (hs t) ht hl

/-- Identified diagrams have their legs at sites `e t` together. -/
theorem Iso.forall_exists_mem_legs {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E)
    (hD : ∀ l, ∃ t, l ∈ D.legs (e t)) : ∀ l, ∃ t, l ∈ E.legs (e t) := by
  obtain ⟨f, g, -, hl⟩ := h
  intro l
  obtain ⟨t, ht⟩ := hD (g.symm l)
  refine ⟨t, ?_⟩
  rw [(SiteKind.SameLegs.perm (hl (e t))).mem_iff]
  exact List.mem_map.mpr ⟨g.symm l, ht, g.apply_symm_apply l⟩

/-- Identified diagrams with all legs at sites `e t` are identified on the sites `T`, when each
site `e t` has the kind of `t`. -/
theorem Iso.restrictSites {κT : T → SiteKind} {κ : S → SiteKind} (he : Injective e)
    (hκ : ∀ t, κ (e t) = κT t) {D E : TangleDiagram S} (h : Iso κ D E)
    (hD : ∀ l, ∃ t, l ∈ D.legs (e t)) (hE : ∀ l, ∃ t, l ∈ E.legs (e t)) :
    Iso κT (D.restrictSites he hD) (E.restrictSites he hE) := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact ⟨f, g, hg, fun t => hκ t ▸ hl (e t)⟩

/-- After a leg at a site `e t₀` is merged into another leg, all legs lie at sites `e t` exactly
when they did before. -/
theorem forall_exists_mem_fuse_legs_iff (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {t₀ : T}
    (hq : q ∈ D.legs (e t₀)) :
    (∀ l, ∃ t, l ∈ (D.fuse p q hpq).legs (e t)) ↔ ∀ l, ∃ t, l ∈ D.legs (e t) := by
  constructor
  · intro h l
    by_cases hl : l = q
    · exact ⟨t₀, hl ▸ hq⟩
    · obtain ⟨t, ht⟩ := h ⟨l, hl⟩
      exact ⟨t, (mem_fuse_legs D hpq (e t) ⟨l, hl⟩).mp ht⟩
  · intro h l
    obtain ⟨t, ht⟩ := h l.1
    exact ⟨t, (mem_fuse_legs D hpq (e t) l).mpr ht⟩

/-- After the legs are renamed, all legs lie at sites `e t` exactly when they did before. -/
theorem forall_exists_mem_permLegs_legs_iff (D : TangleDiagram S) (σ : Equiv.Perm D.L) :
    (∀ l, ∃ t, l ∈ (D.permLegs σ).legs (e t)) ↔ ∀ l, ∃ t, l ∈ D.legs (e t) := by
  constructor
  · intro h l
    obtain ⟨t, ht⟩ := h (σ l)
    exact ⟨t, by simpa using (mem_permLegs_legs D σ (e t) (σ l)).mp ht⟩
  · intro h l
    obtain ⟨t, ht⟩ := h (σ.symm l)
    exact ⟨t, (mem_permLegs_legs D σ (e t) l).mpr ht⟩

/-- A diagram on the sites `S` all of whose legs but one, `ℓ`, lie at sites `e t`, as a diagram
on the sites `T`, with the leg `ℓ` placed first at the site `p`. -/
def restrictSitesExcept [DecidableEq T] (D : TangleDiagram S) (he : Injective e) (p : T)
    (ℓ : D.L) (hℓ : ∀ t, ℓ ∉ D.legs (e t)) (hD : ∀ l, l ≠ ℓ → ∃ t, l ∈ D.legs (e t)) :
    TangleDiagram T where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun t => (if t = p then [ℓ] else []) ++ D.legs (e t)
  legs_nodup := fun t => by
    by_cases ht : t = p
    · simpa [ht] using ⟨hℓ p, D.legs_nodup (e p)⟩
    · simpa [ht] using D.legs_nodup (e t)
  legs_disjoint := fun t u htu a ha hb => by
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · by_cases ht : t = p <;> by_cases hu : u = p <;> simp_all
    · by_cases ht : t = p
      · simp only [ht, if_true, List.mem_singleton] at ha
        exact hℓ u (ha ▸ hb)
      · simp [ht] at ha
    · by_cases hu : u = p
      · simp only [hu, if_true, List.mem_singleton] at hb
        exact hℓ t (hb ▸ ha)
      · simp [hu] at hb
    · exact D.legs_disjoint (e t) (e u) (fun h => htu (he h)) ha hb
  legs_cover := fun l => by
    by_cases hl : l = ℓ
    · exact ⟨p, by simp [hl]⟩
    · obtain ⟨t, ht⟩ := hD l hl
      exact ⟨t, List.mem_append_right _ ht⟩
  linked_leg := D.linked_leg

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S T : Type} (κT : T → SiteKind) (κ : S → SiteKind)
  {e : T → S} (he : Injective e) (hκ : ∀ t, κ (e t) = κT t)

open Classical in
/-- The projection of the space of diagrams on the sites `S` onto the space of diagrams on the
sites `T`, along an injection `e : T → S` such that each site `e t` has the kind of `t`: the
class of a diagram all of whose legs lie at sites `e t` goes to the class of the same diagram,
and the class of a diagram with a leg at another site goes to zero. -/
def restrictSites : TangleSpace k κ →ₗ[k] TangleSpace k κT :=
  lift (fun D => if hD : ∀ l, ∃ t, l ∈ D.legs (e t) then of k κT (D.restrictSites he hD) else 0)
    (fun D E h => by
      by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
      · rw [dif_pos hD, dif_pos (h.forall_exists_mem_legs hD)]
        exact of_iso (h.restrictSites he hκ hD (h.forall_exists_mem_legs hD))
      · rw [dif_neg hD, dif_neg fun hE => hD (h.symm.forall_exists_mem_legs hE)])
    (fun D v i j hij => by
      by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
      · have h1 : (if h : ∀ l, ∃ t, l ∈ (D.swapSlots v i j).legs (e t) then
            of k κT ((D.swapSlots v i j).restrictSites he h) else 0)
            = of k κT ((D.restrictSites he hD).swapSlots v i j) := dif_pos hD
        rw [dif_pos hD]
        exact h1.trans (of_swapSlots (D.restrictSites he hD) v hij)
      · have h1 : (if h : ∀ l, ∃ t, l ∈ (D.swapSlots v i j).legs (e t) then
            of k κT ((D.swapSlots v i j).restrictSites he h) else 0) = 0 := dif_neg hD
        rw [dif_neg hD, neg_zero]
        exact h1)
    (fun D v w hvw hne => by
      by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
      · have h1 : (if h : ∀ l, ∃ t, l ∈ (D.ihxSwap v w 1 hvw (by decide)).legs (e t) then
            of k κT ((D.ihxSwap v w 1 hvw (by decide)).restrictSites he h) else 0)
            = of k κT ((D.restrictSites he hD).ihxSwap v w 1 hvw (by decide)) := dif_pos hD
        have h2 : (if h : ∀ l, ∃ t, l ∈ (D.ihxSwap v w 2 hvw (by decide)).legs (e t) then
            of k κT ((D.ihxSwap v w 2 hvw (by decide)).restrictSites he h) else 0)
            = of k κT ((D.restrictSites he hD).ihxSwap v w 2 hvw (by decide)) := dif_pos hD
        rw [dif_pos hD]
        exact (of_ihx (D.restrictSites he hD) hvw hne).trans
          (congrArg₂ (· + ·) h1.symm h2.symm)
      · have h1 : (if h : ∀ l, ∃ t, l ∈ (D.ihxSwap v w 1 hvw (by decide)).legs (e t) then
            of k κT ((D.ihxSwap v w 1 hvw (by decide)).restrictSites he h) else 0) = 0 :=
          dif_neg hD
        have h2 : (if h : ∀ l, ∃ t, l ∈ (D.ihxSwap v w 2 hvw (by decide)).legs (e t) then
            of k κT ((D.ihxSwap v w 2 hvw (by decide)).restrictSites he h) else 0) = 0 :=
          dif_neg hD
        rw [dif_neg hD]
        exact ((congrArg₂ (· + ·) h1 h2).trans (add_zero 0)).symm)
    (fun D s l₁ l₂ p q hpq hs hl => by
      have hp : p ∈ D.legs s := by rw [hl]; simp
      have hq : q ∈ D.legs s := by rw [hl]; simp
      by_cases hrange : ∃ t₀, e t₀ = s
      · obtain ⟨t₀, rfl⟩ := hrange
        by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
        · rw [dif_pos ((forall_exists_mem_fuse_legs_iff D hpq hq).mpr hD),
            dif_pos ((forall_exists_mem_permLegs_legs_iff D _).mpr hD), dif_pos hD]
          exact of_stu (D.restrictSites he hD) hpq (s := t₀) (hκ t₀ ▸ hs) hl
        · rw [dif_neg fun h => hD ((forall_exists_mem_fuse_legs_iff D hpq hq).mp h),
            dif_neg fun h => hD ((forall_exists_mem_permLegs_legs_iff D _).mp h), dif_neg hD,
            sub_zero]
      · have hs' : ∀ t, e t ≠ s := fun t ht => hrange ⟨t, ht⟩
        rw [dif_neg (not_forall_exists_mem_legs_of_mem (D.fuse p q hpq) hs'
            ((mem_fuse_legs D hpq s ⟨p, hpq⟩).mpr hp)),
          dif_neg (not_forall_exists_mem_legs_of_mem D hs' hp),
          dif_neg (not_forall_exists_mem_legs_of_mem (D.permLegs (Equiv.swap p q)) hs'
            ((mem_permLegs_legs D _ s p).mpr (by simpa using hq))), sub_zero])
    (fun D s ℓ hs hℓ => by
      by_cases hrange : ∃ t₀, e t₀ = s
      · obtain ⟨t₀, rfl⟩ := hrange
        by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
        · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
            (of_link (k := k) (κ := κT) (D.restrictSites he hD) (s := t₀) (hκ t₀ ▸ hs) hℓ)
          have h1 : (if h : ∀ l, ∃ t, l ∈ (D.fuse v.1 ℓ v.2).legs (e t) then
              of k κT ((D.fuse v.1 ℓ v.2).restrictSites he h) else 0)
              = of k κT ((D.restrictSites he hD).fuse v.1 ℓ v.2) :=
            dif_pos ((forall_exists_mem_fuse_legs_iff D v.2 hℓ).mpr hD)
          rw [h1]
          rfl
        · refine Finset.sum_eq_zero fun v _ => ?_
          rw [dif_neg fun h => hD ((forall_exists_mem_fuse_legs_iff D v.2 hℓ).mp h), ite_self]
      · have hs' : ∀ t, e t ≠ s := fun t ht => hrange ⟨t, ht⟩
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with hv h
        · exact absurd h (not_forall_exists_mem_legs_of_mem (D.fuse v.1 ℓ v.2) hs'
            ((mem_fuse_legs D v.2 s ⟨v.1, v.2⟩).mpr hv))
        · rfl
        · rfl)

open Classical in
/-- The projection on the class of a diagram. -/
theorem restrictSites_of (D : TangleDiagram S) :
    restrictSites k κT κ he hκ (of k κ D) =
      if hD : ∀ l, ∃ t, l ∈ D.legs (e t) then of k κT (D.restrictSites he hD) else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The projection is a left inverse of the passage to the larger set of sites. -/
theorem restrictSites_embedSites {r : S → Option T} (h : IsPartialInv e r)
    (x : TangleSpace k κT) :
    restrictSites k κT κ h.injective hκ (embedSites k κT κ h hκ x) = x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    have hD : ∀ l, ∃ t, l ∈ (D.embedSites h).legs (e t) := fun l => by
      obtain ⟨t, ht⟩ := D.legs_cover l
      exact ⟨t, (embedSites_legs_apply D h t).symm ▸ ht⟩
    rw [embedSites_of, restrictSites_of, dif_pos hD]
    exact of_iso (Iso.of_same (V := D.V) (L := D.L) rfl
      (fun t => embedSites_legs_apply D h t) ..)
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-- The passage to a larger set of sites is injective. -/
theorem embedSites_injective {r : S → Option T} (h : IsPartialInv e r) :
    Injective (embedSites k κT κ h hκ) :=
  Function.LeftInverse.injective (g := restrictSites k κT κ h.injective hκ)
    (restrictSites_embedSites k κT κ hκ h)

variable {k κT κ}

/-- The projection carries the link relator, at a colour `e p`, of a free leg of a diagram into
the span of the link relators at `p`: it vanishes, or it is the link relator of the same leg of
the diagram on the sites `T`, the leg being moved to the colour `p` if its colour is not in the
range of `e`. -/
theorem restrictSites_linkRelator_mem [DecidableEq T] (p : T)
    (hp : κT p = SiteKind.asterisk ∨ κT p = SiteKind.circledAsterisk) (D : TangleDiagram S)
    {u : S} {ℓ : D.L} (hu : κ u = SiteKind.asterisk ∨ κ u = SiteKind.circledAsterisk)
    (hℓ : ℓ ∈ D.legs u) :
    restrictSites k κT κ he hκ (linkRelator κ (e p) D ℓ) ∈ linkRelators κT p := by
  classical
  unfold linkRelator
  rw [map_sum]
  by_cases hD' : ∀ l, l ≠ ℓ → ∃ t, l ∈ D.legs (e t)
  · have hfuse : ∀ v : {v : D.L // v ≠ ℓ}, ∀ l, ∃ t, l ∈ (D.fuse v.1 ℓ v.2).legs (e t) :=
      fun v l => by
        obtain ⟨t, ht⟩ := hD' l.1 l.2
        exact ⟨t, (mem_fuse_legs D v.2 (e t) l).mpr ht⟩
    by_cases hrange : ∃ u₀, e u₀ = u
    · -- the leg lies at a site of the smaller set
      obtain ⟨u₀, rfl⟩ := hrange
      have hD : ∀ l, ∃ t, l ∈ D.legs (e t) := fun l => by
        by_cases hl : l = ℓ
        · exact ⟨u₀, hl ▸ hℓ⟩
        · exact hD' l hl
      have hterm : ∀ v : {v : D.L // v ≠ ℓ},
          restrictSites k κT κ he hκ
            (if v.1 ∈ D.legs (e p) then of k κ (D.fuse v.1 ℓ v.2) else 0)
          = if v.1 ∈ D.legs (e p) then of k κT ((D.restrictSites he hD).fuse v.1 ℓ v.2)
            else 0 := by
        intro v
        by_cases hv : v.1 ∈ D.legs (e p)
        · rw [if_pos hv, if_pos hv, restrictSites_of, dif_pos (hfuse v)]
          rfl
        · rw [if_neg hv, if_neg hv, map_zero]
      rw [Finset.sum_congr rfl fun v _ => hterm v]
      exact Submodule.subset_span ⟨D.restrictSites he hD, u₀, ℓ, hκ u₀ ▸ hu, hℓ, rfl⟩
    · -- the leg lies at another site: it is moved to the colour `p`
      have hℓ' : ∀ t, ℓ ∉ D.legs (e t) := fun t ht =>
        D.legs_disjoint (e t) u (fun h => hrange ⟨t, h⟩) ht hℓ
      have hmem : ∀ v : {v : D.L // v ≠ ℓ},
          v.1 ∈ (if p = p then [ℓ] else []) ++ D.legs (e p) ↔ v.1 ∈ D.legs (e p) := by
        intro v
        simp [v.2]
      have hterm : ∀ v : {v : D.L // v ≠ ℓ},
          restrictSites k κT κ he hκ
            (if v.1 ∈ D.legs (e p) then of k κ (D.fuse v.1 ℓ v.2) else 0)
          = if v.1 ∈ (if p = p then [ℓ] else []) ++ D.legs (e p) then
              of k κT ((D.restrictSitesExcept he p ℓ hℓ' hD').fuse v.1 ℓ v.2)
            else 0 := by
        intro v
        by_cases hv : v.1 ∈ D.legs (e p)
        · rw [if_pos hv, if_pos ((hmem v).mpr hv), restrictSites_of, dif_pos (hfuse v)]
          refine of_iso (Iso.of_same (V := Option D.V) (L := {l : D.L // l ≠ ℓ}) rfl
            (fun t => ?_) ..)
          change (D.legs (e t)).filterMap
              (fun l : D.L => if h : l ≠ ℓ then some (⟨l, h⟩ : {l : D.L // l ≠ ℓ}) else none)
            = (((if t = p then [ℓ] else []) ++ D.legs (e t)).filterMap
              (fun l : D.L => if h : l ≠ ℓ then some (⟨l, h⟩ : {l : D.L // l ≠ ℓ}) else none))
          rw [List.filterMap_append]
          by_cases ht : t = p <;> simp [ht]
        · rw [if_neg hv, if_neg (fun h => hv ((hmem v).mp h)), map_zero]
      rw [Finset.sum_congr rfl fun v _ => hterm v]
      refine Submodule.subset_span
        ⟨D.restrictSitesExcept he p ℓ hℓ' hD', p, ℓ, hp, ?_, rfl⟩
      change ℓ ∈ (if p = p then [ℓ] else []) ++ D.legs (e p)
      simp
  · -- some other leg lies outside the range: every term vanishes
    refine Submodule.sum_mem _ fun v _ => ?_
    have hnot : ¬ ∀ l, ∃ t, l ∈ (D.fuse v.1 ℓ v.2).legs (e t) := fun h =>
      hD' fun l hl => by
        obtain ⟨t, ht⟩ := h ⟨l, hl⟩
        exact ⟨t, (mem_fuse_legs D v.2 (e t) ⟨l, hl⟩).mp ht⟩
    split_ifs
    · rw [restrictSites_of, dif_neg hnot]
      exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _

/-- The projection onto the diagrams on the sites `T` carries the span of the link relators at a
free colour `e p` into the span of the link relators at `p`. -/
theorem restrictSites_mem_linkRelators [DecidableEq T] (p : T)
    (hp : κT p = SiteKind.asterisk ∨ κT p = SiteKind.circledAsterisk) {x : TangleSpace k κ}
    (hx : x ∈ linkRelators κ (e p)) :
    restrictSites k κT κ he hκ x ∈ linkRelators κT p := by
  have key : linkRelators (k := k) κ (e p) ≤
      (linkRelators (k := k) κT p).comap (restrictSites k κT κ he hκ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, u, ℓ, hu, hℓ, rfl⟩
    exact restrictSites_linkRelator_mem he hκ p hp D hu hℓ
  exact key hx

end TangleSpace

end Jacobi

end
