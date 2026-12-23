/-
Chord diagrams whose feet are points of the sites, given by keys.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Sorted
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Legs

/-!
# Chord diagrams with located feet

A family of chords numbered by `ι` is *located* by a site and a key for each of its feet: the
feet of a site are met in the order of their keys.  This gives a chord diagram on the sites
(`Kontsevich.Milnor.keyedClass`).  The class depends only on the comparisons of the keys of the
feet of each site and not on the numbering of the chords (`keyedClass_reindex`).

The main statement, `apply_keyedClass_move`, describes the effect of moving along its site the
foot `q` of a chord whose other foot lies on the extra strand `*`: for a linear map that vanishes
on the diagrams with a component having two legs on `*`, the value changes by the sum, over the
feet `b` that `q` passes and whose chords do not end on `*`, of the differences of the values on
the two diagrams in which `q` stands at the place of `b` and `b` has been moved to `*`, just
after and just before the other foot of `q`.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi TangleDiagram

variable {ι ι' S K K' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [DecidableEq S] [LinearOrder K] [LinearOrder K']

/-- The feet of the site `s`, by increasing key. -/
def keyedLegs (site : ι × Bool → S) (key : ι × Bool → K) (s : S) : List (ι × Bool) :=
  sortBy key (Finset.univ.filter fun x => site x = s)

/-- Two feet of one site have different keys. -/
def KeyInj (site : ι × Bool → S) (key : ι × Bool → K) : Prop :=
  ∀ x y, site x = site y → key x = key y → x = y

variable {site : ι × Bool → S} {key : ι × Bool → K}

omit [DecidableEq ι] [LinearOrder K] in
/-- The key is injective on the feet of each site. -/
theorem KeyInj.injOn (h : KeyInj site key) (s : S) :
    Set.InjOn key (Finset.univ.filter fun x => site x = s : Finset (ι × Bool)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  exact h x y (hx.2.trans hy.2.symm) hxy

omit [DecidableEq ι] in
/-- The feet listed on a site are the feet of this site. -/
@[simp]
theorem mem_keyedLegs {s : S} {x : ι × Bool} : x ∈ keyedLegs site key s ↔ site x = s := by
  simp [keyedLegs]

omit [DecidableEq ι] in
/-- No foot is listed twice on a site. -/
theorem nodup_keyedLegs (site : ι × Bool → S) (key : ι × Bool → K) (s : S) :
    (keyedLegs site key s).Nodup :=
  nodup_sortBy _ _

omit [DecidableEq ι] in
/-- The lists of the feet of the sites by increasing key list every foot exactly once. -/
theorem isLegsOf_keyedLegs (site : ι × Bool → S) (key : ι × Bool → K) :
    IsLegsOf site (keyedLegs site key) :=
  ⟨nodup_keyedLegs site key, fun _ _ => mem_keyedLegs⟩

omit [DecidableEq ι] in
/-- Along the list of the feet of a site the key does not decrease. -/
theorem pairwise_keyedLegs (site : ι × Bool → S) (key : ι × Bool → K) (s : S) :
    (keyedLegs site key s).Pairwise fun a b => key a ≤ key b :=
  pairwise_sortBy _ _

omit [DecidableEq ι] in
/-- Along the list of the feet of a site the key increases, when different feet of a
site have different keys. -/
theorem pairwise_lt_keyedLegs (h : KeyInj site key) (s : S) :
    (keyedLegs site key s).Pairwise fun a b => key a < key b :=
  pairwise_lt_sortBy (h.injOn s)

omit [DecidableEq ι] in
/-- The list of the feet of a site is the only list of these feet, without repetition, along
which the key does not decrease. -/
theorem eq_keyedLegs (h : KeyInj site key) {s : S} {l : List (ι × Bool)} (hl : l.Nodup)
    (hmem : ∀ x, x ∈ l ↔ site x = s) (hp : l.Pairwise fun a b => key a ≤ key b) :
    l = keyedLegs site key s :=
  eq_sortBy (h.injOn s) hl (fun x => by simp [hmem]) hp

omit [DecidableEq ι] in
/-- The list of the feet of a site depends only on the feet of the site and on the comparisons
of their keys. -/
theorem keyedLegs_congr {site' : ι × Bool → S} {key' : ι × Bool → K'} (h' : KeyInj site' key')
    {s : S} (hs : ∀ x, site x = s ↔ site' x = s)
    (hk : ∀ x y, site x = s → site y = s → key x ≤ key y → key' x ≤ key' y) :
    keyedLegs site key s = keyedLegs site' key' s :=
  eq_keyedLegs h' (nodup_keyedLegs site key s) (fun x => by rw [mem_keyedLegs, hs])
    ((pairwise_keyedLegs site key s).imp_of_mem fun ha hb hab =>
      hk _ _ (mem_keyedLegs.mp ha) (mem_keyedLegs.mp hb) hab)

variable (k : Type*) [CommRing k]

/-- The class of the chord diagram of a located family of chords: the feet of each site are met
by increasing key. -/
def keyedClass (κ : S → SiteKind) (site : ι × Bool → S) (key : ι × Bool → K) : TangleSpace k κ :=
  legsClass k κ (keyedLegs site key)

variable {k}

/-- The class of the diagram of a located family of chords does not depend on the numbering of
the chords: a bijection of the feet that respects the chords, the sites and the comparisons of
the keys on each site identifies the diagrams. -/
theorem keyedClass_reindex (κ : S → SiteKind) {site' : ι' × Bool → S} {key' : ι' × Bool → K'}
    (h : KeyInj site key) (g : ι' × Bool ≃ ι × Bool)
    (hg : ∀ x, g (otherFoot x) = otherFoot (g x)) (hsite : ∀ x, site (g x) = site' x)
    (hk : ∀ x y, site' x = site' y → key' x ≤ key' y → key (g x) ≤ key (g y)) :
    keyedClass k κ site' key' = keyedClass k κ site key := by
  unfold keyedClass
  rw [legsClass_eq κ (isLegsOf_keyedLegs site' key'), legsClass_eq κ (isLegsOf_keyedLegs site key)]
  refine (TangleSpace.of_iso (Iso.of_pair (D := legsDiagram (isLegsOf_keyedLegs site' key'))
    (E := legsDiagram (isLegsOf_keyedLegs site key)) (Equiv.refl (Fin 0)) g ?_ ?_)).symm
  · rintro (⟨v, _⟩ | x)
    · exact v.elim0
    · exact congrArg Sum.inr (hg x).symm
  · intro s
    refine SiteKind.SameLegs.of_eq _ ?_
    change keyedLegs site key s = (keyedLegs site' key' s).map g
    refine (eq_keyedLegs h ?_ ?_ ?_).symm
    · exact (nodup_keyedLegs site' key' s).map g.injective
    · intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hsite]
        exact mem_keyedLegs.mp hy
      · intro hx
        refine ⟨g.symm x, mem_keyedLegs.mpr ?_, g.apply_symm_apply x⟩
        rw [← hsite, g.apply_symm_apply, hx]
    · rw [List.pairwise_map]
      exact (pairwise_keyedLegs site' key' s).imp_of_mem fun ha hb hab =>
        hk _ _ ((mem_keyedLegs.mp ha).trans (mem_keyedLegs.mp hb).symm) hab

/-! ### Moving a foot to another site -/

section moved

variable {site : ι × Bool → S} {key : ι × Bool → K} {q b : ι × Bool} {ρ : S} {c₀ : K}

omit [Fintype ι] [DecidableEq S] [LinearOrder K] in
/-- The keys after the foot `b` has been moved to the site `ρ` with the key `c₀`, and the foot
`q` has taken the key of `b`, still separate the feet of each site. -/
theorem KeyInj.moved (h : KeyInj site key) (hqb : site q = site b)
    (hρ : site q ≠ ρ) (hc₀ : ∀ x, site x = ρ → key x ≠ c₀) :
    KeyInj (Function.update site b ρ) (Function.update (Function.update key q (key b)) b c₀) := by
  have hkb : ∀ x, x ≠ b → Function.update (Function.update key q (key b)) b c₀ x =
      if x = q then key b else key x := by
    intro x hx
    rw [Function.update_of_ne hx]
    by_cases hxq : x = q
    · rw [hxq, Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne hxq, if_neg hxq]
  have hbad : ∀ y, y ≠ b → Function.update site b ρ y = ρ →
      Function.update (Function.update key q (key b)) b c₀ y ≠ c₀ := by
    intro y hy hsy
    rw [Function.update_of_ne hy] at hsy
    have hyq : y ≠ q := fun e => hρ (e ▸ hsy)
    rw [hkb y hy, if_neg hyq]
    exact hc₀ y hsy
  intro x y hs hk
  by_cases hx : x = b
  · by_cases hy : y = b
    · rw [hx, hy]
    · exfalso
      rw [hx, Function.update_self] at hs hk
      exact hbad y hy hs.symm hk.symm
  · by_cases hy : y = b
    · exfalso
      rw [hy, Function.update_self] at hs hk
      exact hbad x hx hs hk
    · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hs
      rw [hkb x hx, hkb y hy] at hk
      by_cases hxq : x = q
      · by_cases hyq : y = q
        · rw [hxq, hyq]
        · exfalso
          rw [if_pos hxq, if_neg hyq] at hk
          exact hy (h y b (hs.symm.trans (hxq ▸ hqb)) hk.symm)
      · by_cases hyq : y = q
        · exfalso
          rw [if_neg hxq, if_pos hyq] at hk
          exact hx (h x b (hs.trans (hyq ▸ hqb)) hk)
        · rw [if_neg hxq, if_neg hyq] at hk
          exact h x y hs hk

/-- After the foot `b` has been moved to another site and the foot `q` has taken its key, the
list of the site of `q` is the list of the other feet of that site with `b` replaced by `q`. -/
theorem keyedLegs_moved_self (h : KeyInj site key) (hqb : site q = site b) (hne : q ≠ b)
    (hρ : site q ≠ ρ) (hc₀ : ∀ x, site x = ρ → key x ≠ c₀) :
    keyedLegs (Function.update site b ρ) (Function.update (Function.update key q (key b)) b c₀)
        (site q) =
      (sortBy key ((Finset.univ.filter fun x => site x = site q).erase q)).map
        fun x => if x = b then q else x := by
  have hmemR : ∀ x, x ∈ sortBy key ((Finset.univ.filter fun x => site x = site q).erase q) ↔
      x ≠ q ∧ site x = site q := by
    intro x
    simp
  refine (eq_keyedLegs (h.moved hqb hρ hc₀) ?_ ?_ ?_).symm
  · refine (List.nodup_map_iff_inj_on (nodup_sortBy _ _)).mpr ?_
    intro x hx y hy hxy
    have hxq := ((hmemR x).mp hx).1
    have hyq := ((hmemR y).mp hy).1
    by_cases hxb : x = b
    · by_cases hyb : y = b
      · rw [hxb, hyb]
      · rw [if_pos hxb, if_neg hyb] at hxy
        exact absurd hxy.symm hyq
    · by_cases hyb : y = b
      · rw [if_neg hxb, if_pos hyb] at hxy
        exact absurd hxy hxq
      · rwa [if_neg hxb, if_neg hyb] at hxy
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := (hmemR y).mp hy
      by_cases hyb : y = b
      · rw [if_pos hyb, Function.update_of_ne hne]
      · rw [if_neg hyb, Function.update_of_ne hyb]
        exact hy'.2
    · intro hx
      by_cases hxb : x = b
      · rw [hxb, Function.update_self] at hx
        exact absurd hx.symm hρ
      · rw [Function.update_of_ne hxb] at hx
        by_cases hxq : x = q
        · exact ⟨b, (hmemR b).mpr ⟨Ne.symm hne, hqb.symm⟩, by rw [if_pos rfl, hxq]⟩
        · exact ⟨x, (hmemR x).mpr ⟨hxq, hx⟩, if_neg hxb⟩
  · rw [List.pairwise_map]
    refine (pairwise_sortBy key _).imp_of_mem ?_
    intro x y hx hy hxy
    have key_ren : ∀ z, z ∈ sortBy key ((Finset.univ.filter fun x => site x = site q).erase q) →
        Function.update (Function.update key q (key b)) b c₀ (if z = b then q else z) = key z := by
      intro z hz
      have hzq := ((hmemR z).mp hz).1
      by_cases hzb : z = b
      · rw [if_pos hzb, Function.update_of_ne hne, Function.update_self, hzb]
      · rw [if_neg hzb, Function.update_of_ne hzb, Function.update_of_ne hzq]
    rw [key_ren x hx, key_ren y hy]
    exact hxy

/-- After the foot `b` has been moved to the site `ρ`, the lists of the sites other than `ρ` and
the former site of `b` have not changed. -/
theorem keyedLegs_moved_of_ne (h : KeyInj site key) (hqb : site q = site b) {s : S}
    (hs : s ≠ site q) (hsρ : s ≠ ρ) :
    keyedLegs (Function.update site b ρ) (Function.update (Function.update key q (key b)) b c₀) s =
      keyedLegs site key s := by
  have hsite : ∀ x, Function.update site b ρ x = s ↔ site x = s := by
    intro x
    by_cases hx : x = b
    · rw [hx, Function.update_self]
      constructor
      · intro e
        exact absurd e.symm hsρ
      · intro e
        exact absurd (e.symm.trans hqb.symm) hs
    · rw [Function.update_of_ne hx]
  refine keyedLegs_congr h hsite ?_
  intro x y hx hy hxy
  have key_eq : ∀ z, Function.update site b ρ z = s →
      Function.update (Function.update key q (key b)) b c₀ z = key z := by
    intro z hz
    have hz' := (hsite z).mp hz
    have hzb : z ≠ b := fun e => hs ((e ▸ hz').symm.trans hqb.symm)
    have hzq : z ≠ q := fun e => hs (e ▸ hz').symm
    rw [Function.update_of_ne hzb, Function.update_of_ne hzq]
  rwa [key_eq x hx, key_eq y hy] at hxy

/-- After the foot `b` has been moved to the site `ρ` with the key `c₀`, it stands on `ρ`
between the feet with smaller keys and those with larger keys. -/
theorem keyedLegs_moved_target (h : KeyInj site key) (hqb : site q = site b)
    (hρ : site q ≠ ρ) (hc₀ : ∀ x, site x = ρ → key x ≠ c₀) :
    keyedLegs (Function.update site b ρ) (Function.update (Function.update key q (key b)) b c₀) ρ =
      (keyedLegs site key ρ).filter (fun x => decide (key x < c₀)) ++
        b :: (keyedLegs site key ρ).filter (fun x => decide (c₀ < key x)) := by
  have hbρ : site b ≠ ρ := fun e => hρ (hqb.trans e)
  have hFb : b ∉ (Finset.univ.filter fun x => site x = ρ : Finset (ι × Bool)) := by
    simp [hbρ]
  have hF : (Finset.univ.filter fun x => Function.update site b ρ x = ρ : Finset (ι × Bool)) =
      insert b (Finset.univ.filter fun x => site x = ρ) := by
    ext x
    by_cases hx : x = b
    · simp [hx]
    · simp [hx]
  have key_eq : ∀ z, site z = ρ →
      Function.update (Function.update key q (key b)) b c₀ z = key z := by
    intro z hz
    have hzb : z ≠ b := fun e => hbρ (e ▸ hz)
    have hzq : z ≠ q := fun e => hρ (e ▸ hz)
    rw [Function.update_of_ne hzb, Function.update_of_ne hzq]
  have hsort : sortBy (Function.update (Function.update key q (key b)) b c₀)
      (Finset.univ.filter fun x => site x = ρ) = keyedLegs site key ρ := by
    refine sortBy_congr (h.injOn ρ) ?_
    intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    rwa [key_eq x hx.2, key_eq y hy.2] at hxy
  have hinj := (h.moved hqb hρ hc₀).injOn ρ
  rw [hF] at hinj
  unfold keyedLegs at hsort ⊢
  rw [hF, sortBy_insert hFb hinj, hsort, Function.update_self]
  congr 1
  · refine List.filter_congr fun x hx => ?_
    rw [key_eq x (by simpa using hx)]
  · congr 1
    refine List.filter_congr fun x hx => ?_
    rw [key_eq x (by simpa using hx)]

end moved

/-! ### Moving the foot of a chord that ends on the extra strand -/

section star

variable {S' : Type} [DecidableEq S'] {site : ι × Bool → S' ⊕ Unit} {key : ι × Bool → K}
  {M : Type*} [AddCommGroup M] [Module k M]

/-- Moving forward the foot `q` of a chord whose other foot lies on the extra strand `*`.  Let
`q` get the larger key `c`, and let `cm < cp` be two keys just before and just after the other
foot of `q` among the feet of `*`.  For a linear map `ℓ` that vanishes on the diagrams with a
component having two legs on `*`, the value of `ℓ` on the new diagram minus its value on the old
one is the sum, over the feet `b` of the site of `q` with keys between the old and the new key of
`q` whose chord does not end on `*`, of the value of `ℓ` on the diagram in which `q` has the key
of `b` and `b` stands on `*` with the key `cp`, minus the value on the same diagram with `b` at
the key `cm`. -/
theorem apply_keyedClass_move (κ : S' ⊕ Unit → SiteKind) (ℓ : TangleSpace k κ →ₗ[k] M)
    (hℓ : ∀ x ∈ Forest.starPart k κ, ℓ x = 0)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hkey : KeyInj site key)
    {q : ι × Bool} (hqσ : site q ≠ Sum.inr ()) (hq : site (otherFoot q) = Sum.inr ()) {c : K}
    (hc : key q < c) (hc' : ∀ x, site x = site q → key x ≠ c) {cm cp : K}
    (hcm : cm < key (otherFoot q)) (hcp : key (otherFoot q) < cp)
    (hm : ∀ x, site x = Sum.inr () → key x < key (otherFoot q) → key x < cm)
    (hp : ∀ x, site x = Sum.inr () → key (otherFoot q) < key x → cp < key x) :
    ℓ (keyedClass k κ site (Function.update key q c)) - ℓ (keyedClass k κ site key) =
      ∑ b ∈ Finset.univ.filter (fun b => site b = site q ∧ key q < key b ∧ key b < c ∧
          site (otherFoot b) ≠ Sum.inr ()),
        (ℓ (keyedClass k κ (Function.update site b (Sum.inr ()))
            (Function.update (Function.update key q (key b)) b cp)) -
          ℓ (keyedClass k κ (Function.update site b (Sum.inr ()))
            (Function.update (Function.update key q (key b)) b cm))) := by
  classical
  -- the feet of the site of `q` other than `q`
  have hqF : q ∈ (Finset.univ.filter fun x => site x = site q : Finset (ι × Bool)) := by simp
  obtain ⟨R, hR⟩ : ∃ R, R = sortBy key ((Finset.univ.filter fun x => site x = site q).erase q) :=
    ⟨_, rfl⟩
  have hRmem : ∀ x, x ∈ R ↔ x ≠ q ∧ site x = site q := by
    intro x
    rw [hR]
    simp
  have hRp : R.Pairwise fun a b => key a ≤ key b := by
    rw [hR]
    exact pairwise_sortBy _ _
  have hRq : ∀ x ∈ R, key x ≠ key q := fun x hx e =>
    ((hRmem x).mp hx).1 (hkey x q ((hRmem x).mp hx).2 e)
  have hRc : ∀ x ∈ R, key x ≠ c := fun x hx => hc' x ((hRmem x).mp hx).2
  -- the two lists of the site of `q`
  have e1 : keyedLegs site key (site q) = R.filter (fun x => decide (key x < key q)) ++
      q :: R.filter (fun x => decide (key q < key x)) := by
    have hinj := hkey.injOn (site q)
    rw [← Finset.insert_erase hqF] at hinj
    rw [hR]
    unfold keyedLegs
    conv_lhs => rw [← Finset.insert_erase hqF]
    exact sortBy_insert (Finset.notMem_erase q _) hinj
  have hkey' : KeyInj site (Function.update key q c) := by
    intro x y hs hk
    by_cases hx : x = q
    · by_cases hy : y = q
      · rw [hx, hy]
      · rw [hx, Function.update_self, Function.update_of_ne hy] at hk
        exact absurd hk.symm (hc' y (hs.symm.trans (by rw [hx])))
    · by_cases hy : y = q
      · rw [hy, Function.update_self, Function.update_of_ne hx] at hk
        exact absurd hk (hc' x (hs.trans (by rw [hy])))
      · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hk
        exact hkey x y hs hk
  have e2 : keyedLegs site (Function.update key q c) (site q) =
      R.filter (fun x => decide (key x < c)) ++ q :: R.filter (fun x => decide (c < key x)) := by
    have hinj := hkey'.injOn (site q)
    rw [← Finset.insert_erase hqF] at hinj
    have hsort : sortBy (Function.update key q c)
        ((Finset.univ.filter fun x => site x = site q).erase q) = R := by
      rw [hR]
      refine sortBy_congr ((hkey.injOn (site q)).mono (Finset.coe_subset.mpr
        (Finset.erase_subset _ _))) ?_
      intro x hx y hy hxy
      rwa [Function.update_of_ne (Finset.ne_of_mem_erase hx),
        Function.update_of_ne (Finset.ne_of_mem_erase hy)] at hxy
    unfold keyedLegs
    conv_lhs => rw [← Finset.insert_erase hqF]
    rw [sortBy_insert (Finset.notMem_erase q _) hinj, hsort, Function.update_self]
    congr 1
    · refine List.filter_congr fun x hx => ?_
      rw [Function.update_of_ne ((hRmem x).mp hx).1]
    · congr 1
      refine List.filter_congr fun x hx => ?_
      rw [Function.update_of_ne ((hRmem x).mp hx).1]
  -- the block between the two keys
  obtain ⟨l₁, hl₁⟩ : ∃ l₁, l₁ = R.filter (fun x => decide (key x < key q)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = R.filter (fun x => decide (key q < key x ∧ key x < c)) := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = R.filter (fun x => decide (c < key x)) := ⟨_, rfl⟩
  have e1' : keyedLegs site key (site q) = l₁ ++ q :: (B ++ l₂) := by
    rw [e1, filter_gt_eq_append hRp hc hRc, hl₁, hB, hl₂]
  have e2' : keyedLegs site (Function.update key q c) (site q) = l₁ ++ (B ++ q :: l₂) := by
    rw [e2, filter_lt_eq_append hRp hc hRq, hl₁, hB, hl₂, List.append_assoc]
  have hRsplit : l₁ ++ (B ++ l₂) = R := by
    have h1 := filter_append_filter_not hRp (fun x => key x < key q)
      (fun a _ b _ hab hb => lt_of_le_of_lt hab hb)
    have h2 : R.filter (fun x => decide (¬ key x < key q)) =
        R.filter (fun x => decide (key q < key x)) := by
      refine List.filter_congr fun x hx => ?_
      have := hRq x hx
      by_cases h3 : key x < key q
      · simp [h3, not_lt.mpr h3.le]
      · simp [h3, lt_of_le_of_ne (not_lt.mp h3) (Ne.symm this)]
    rw [h2, filter_gt_eq_append hRp hc hRc] at h1
    rw [hl₁, hB, hl₂]
    exact h1
  have elist : keyedLegs site (Function.update key q c) =
      Function.update (keyedLegs site key) (site q) (l₁ ++ (B ++ q :: l₂)) := by
    funext s
    by_cases hs : s = site q
    · rw [hs, Function.update_self, e2']
    · rw [Function.update_of_ne hs]
      refine keyedLegs_congr hkey (fun _ => Iff.rfl) ?_
      intro x y hx hy hxy
      have hxq : x ≠ q := fun e => hs (e ▸ hx).symm
      have hyq : y ≠ q := fun e => hs (e ▸ hy).symm
      rwa [Function.update_of_ne hxq, Function.update_of_ne hyq] at hxy
  -- the list of the extra strand
  have hq'F : otherFoot q ∈ (Finset.univ.filter fun x => site x = Sum.inr () :
      Finset (ι × Bool)) := by simp [hq]
  obtain ⟨T, hT⟩ : ∃ T, T = sortBy key
      ((Finset.univ.filter fun x => site x = Sum.inr ()).erase (otherFoot q)) := ⟨_, rfl⟩
  have hTmem : ∀ x, x ∈ T ↔ x ≠ otherFoot q ∧ site x = Sum.inr () := by
    intro x
    rw [hT]
    simp
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = T.filter (fun x => decide (key x < key (otherFoot q))) :=
    ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = T.filter (fun x => decide (key (otherFoot q) < key x)) :=
    ⟨_, rfl⟩
  have estar : keyedLegs site key (Sum.inr ()) = r₁ ++ otherFoot q :: r₂ := by
    have hinj := hkey.injOn (Sum.inr ())
    rw [← Finset.insert_erase hq'F] at hinj
    rw [hr₁, hr₂, hT]
    unfold keyedLegs
    conv_lhs => rw [← Finset.insert_erase hq'F]
    exact sortBy_insert (Finset.notMem_erase _ _) hinj
  have hr₁lt : ∀ x ∈ r₁, site x = Sum.inr () ∧ key x < key (otherFoot q) := by
    intro x hx
    rw [hr₁, List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨((hTmem x).mp hx.1).2, hx.2⟩
  have hr₂gt : ∀ x ∈ r₂, site x = Sum.inr () ∧ key (otherFoot q) < key x := by
    intro x hx
    rw [hr₂, List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨((hTmem x).mp hx.1).2, hx.2⟩
  -- the move of `q` past the block
  have main := apply_legsClass_move κ ℓ hℓ hqσ (hκ _) (hκ _) (q := q) (r₁ := r₁) (r₂ := r₂) B
    (keyedLegs site key) l₁ l₂ (isLegsOf_keyedLegs site key) estar e1'
  -- the diagrams of the block
  have hcmstar : ∀ x, site x = Sum.inr () → key x ≠ cm := by
    intro x hx e
    rcases lt_trichotomy (key x) (key (otherFoot q)) with h1 | h1 | h1
    · exact absurd (hm x hx h1) (by rw [e]; exact lt_irrefl _)
    · rw [e] at h1
      exact absurd hcm (by rw [h1]; exact lt_irrefl _)
    · have := hp x hx h1
      rw [e] at this
      exact absurd (this.trans hcm) (not_lt.mpr hcp.le)
  have hcpstar : ∀ x, site x = Sum.inr () → key x ≠ cp := by
    intro x hx e
    rcases lt_trichotomy (key x) (key (otherFoot q)) with h1 | h1 | h1
    · have := hm x hx h1
      rw [e] at this
      exact absurd (this.trans hcm) (not_lt.mpr hcp.le)
    · rw [e] at h1
      exact absurd hcp (by rw [h1]; exact lt_irrefl _)
    · exact absurd (hp x hx h1) (by rw [e]; exact lt_irrefl _)
  have hfilter_m_lt : (r₁ ++ otherFoot q :: r₂).filter (fun x => decide (key x < cm)) = r₁ := by
    rw [List.filter_append, List.filter_cons_of_neg (by simpa using hcm.le)]
    have h1 : r₁.filter (fun x => decide (key x < cm)) = r₁ := by
      rw [List.filter_eq_self]
      intro x hx
      simpa using hm x (hr₁lt x hx).1 (hr₁lt x hx).2
    have h2 : r₂.filter (fun x => decide (key x < cm)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simpa using (hcm.trans (hr₂gt x hx).2).le
    rw [h1, h2, List.append_nil]
  have hfilter_m_gt : (r₁ ++ otherFoot q :: r₂).filter (fun x => decide (cm < key x)) =
      otherFoot q :: r₂ := by
    rw [List.filter_append, List.filter_cons_of_pos (by simpa using hcm)]
    have h1 : r₁.filter (fun x => decide (cm < key x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simpa using (hm x (hr₁lt x hx).1 (hr₁lt x hx).2).le
    have h2 : r₂.filter (fun x => decide (cm < key x)) = r₂ := by
      rw [List.filter_eq_self]
      intro x hx
      simpa using hcm.trans (hr₂gt x hx).2
    rw [h1, h2, List.nil_append]
  have hfilter_p_lt : (r₁ ++ otherFoot q :: r₂).filter (fun x => decide (key x < cp)) =
      r₁ ++ [otherFoot q] := by
    rw [List.filter_append, List.filter_cons_of_pos (by simpa using hcp)]
    have h1 : r₁.filter (fun x => decide (key x < cp)) = r₁ := by
      rw [List.filter_eq_self]
      intro x hx
      simpa using (hr₁lt x hx).2.trans hcp
    have h2 : r₂.filter (fun x => decide (key x < cp)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simpa using (hp x (hr₂gt x hx).1 (hr₂gt x hx).2).le
    rw [h1, h2]
  have hfilter_p_gt : (r₁ ++ otherFoot q :: r₂).filter (fun x => decide (cp < key x)) = r₂ := by
    rw [List.filter_append, List.filter_cons_of_neg (by simpa using hcp.le)]
    have h1 : r₁.filter (fun x => decide (cp < key x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simpa using ((hr₁lt x hx).2.trans hcp).le
    have h2 : r₂.filter (fun x => decide (cp < key x)) = r₂ := by
      rw [List.filter_eq_self]
      intro x hx
      simpa using hp x (hr₂gt x hx).1 (hr₂gt x hx).2
    rw [h1, h2, List.nil_append]
  have hident : ∀ b ∈ B, ∀ c₀ : K, (∀ x, site x = Sum.inr () → key x ≠ c₀) →
      keyedLegs (Function.update site b (Sum.inr ()))
          (Function.update (Function.update key q (key b)) b c₀) =
        Function.update (Function.update (keyedLegs site key) (site q)
          ((l₁ ++ (B ++ l₂)).map fun x => if x = b then q else x)) (Sum.inr ())
          ((r₁ ++ otherFoot q :: r₂).filter (fun x => decide (key x < c₀)) ++
            b :: (r₁ ++ otherFoot q :: r₂).filter (fun x => decide (c₀ < key x))) := by
    intro b hb c₀ hc₀
    have hbR : b ∈ R := by
      rw [hB] at hb
      exact (List.mem_filter.mp hb).1
    have hbq : q ≠ b := Ne.symm ((hRmem b).mp hbR).1
    have hqb : site q = site b := ((hRmem b).mp hbR).2.symm
    funext s
    by_cases hs : s = Sum.inr ()
    · rw [hs, Function.update_self, keyedLegs_moved_target hkey hqb hqσ hc₀, estar]
    · rw [Function.update_of_ne hs]
      by_cases hs' : s = site q
      · rw [hs', Function.update_self, keyedLegs_moved_self hkey hqb hbq hqσ hc₀, hRsplit, hR]
      · rw [Function.update_of_ne hs', keyedLegs_moved_of_ne hkey hqb hs' hs]
  have hterm : ∀ b ∈ B,
      (if site (otherFoot b) = Sum.inr () then (0 : M) else
        ℓ (legsClass k κ (Function.update (Function.update (keyedLegs site key) (site q)
            ((l₁ ++ (B ++ l₂)).map fun x => if x = b then q else x)) (Sum.inr ())
            (r₁ ++ b :: otherFoot q :: r₂))) -
          ℓ (legsClass k κ (Function.update (Function.update (keyedLegs site key) (site q)
            ((l₁ ++ (B ++ l₂)).map fun x => if x = b then q else x)) (Sum.inr ())
            (r₁ ++ otherFoot q :: b :: r₂)))) =
      if site (otherFoot b) = Sum.inr () then (0 : M) else
        ℓ (keyedClass k κ (Function.update site b (Sum.inr ()))
            (Function.update (Function.update key q (key b)) b cm)) -
          ℓ (keyedClass k κ (Function.update site b (Sum.inr ()))
            (Function.update (Function.update key q (key b)) b cp)) := by
    intro b hb
    split_ifs
    · rfl
    · unfold keyedClass
      rw [hident b hb cm hcmstar, hident b hb cp hcpstar, hfilter_m_lt, hfilter_m_gt,
        hfilter_p_lt, hfilter_p_gt, List.append_assoc, List.singleton_append]
  rw [List.map_congr_left hterm] at main
  -- from the list of the block to the set of its feet
  have hBnodup : B.Nodup := by
    rw [hB, hR]
    exact (nodup_sortBy _ _).filter _
  have hBfin : B.toFinset = Finset.univ.filter (fun b => site b = site q ∧ key q < key b ∧
      key b < c) := by
    ext x
    rw [List.mem_toFinset, hB, List.mem_filter, hRmem, Finset.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, h3⟩
      exact ⟨Finset.mem_univ _, h1, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨⟨fun e => absurd h2 (by rw [e]; exact lt_irrefl _), h1⟩, h2, h3⟩
  rw [← List.sum_toFinset _ hBnodup, hBfin] at main
  unfold keyedClass at main ⊢
  rw [elist, ← neg_sub, main, ← Finset.sum_neg_distrib]
  have hfil : (Finset.univ.filter (fun b => site b = site q ∧ key q < key b ∧ key b < c ∧
      site (otherFoot b) ≠ Sum.inr ()) : Finset (ι × Bool)) =
      (Finset.univ.filter (fun b => site b = site q ∧ key q < key b ∧ key b < c)).filter
        (fun b => ¬ site (otherFoot b) = Sum.inr ()) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    tauto
  conv_rhs => rw [hfil, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [neg_zero]
  · rw [neg_sub]

end star

end Milnor

end Kontsevich

end
