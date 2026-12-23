import Canon.Homology.SpectralSequence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# The spectral sequence of a filtered complex as one of Mathlib's

Let `K` be a cochain complex of modules whose terms have decreasing filtrations `F`. The terms
`FilteredComplex.page` with the differentials `FilteredComplex.pageDifferential` are the pages of a
`CategoryTheory.CohomologicalSpectralSequence`. Its term with the index `(p, q)` belongs to the
filtration degree `p` of the module `K.X (p + q)`.

## Main definitions

* `FurtherNotions.FilteredPages.page K F r`: the page `r`, a complex of modules over `ℤ × ℤ`.
* `FurtherNotions.FilteredPages.spectralSequence`: the spectral sequence.

## Main results

* `FurtherNotions.FilteredPages.page_d_mk`: the differential of the class of `z` is the class of the
  differential of `z`.
* `FurtherNotions.FilteredPages.nextPageIso_hom_homologyπ`: the isomorphism from the homology of a page
  to the next page keeps the classes of elements.
-/

universe v u

open CategoryTheory FilteredComplex

namespace FurtherNotions.FilteredPages

variable {R : Type u} [Ring R]

section Homology

variable {S : ShortComplex (ModuleCat.{v} R)} {W : Type v} [AddCommGroup W] [Module R W]
  (φ : W →ₗ[R] S.X₂) (h : ∀ w, S.g (φ w) = 0)

/-- The homology classes of a family of cycles. -/
noncomputable def homologyClass : W →ₗ[R] S.homology :=
  (S.liftCycles (ModuleCat.ofHom φ) (by ext w; exact h w) ≫ S.homologyπ).hom

/-- A cycle whose underlying element is `φ w` has the homology class of `w`. -/
theorem homologyπ_eq_homologyClass {c : S.cycles} {w : W} (hc : S.iCycles c = φ w) :
    S.homologyπ c = homologyClass φ h w := by
  refine congrArg S.homologyπ ((ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
    (hc.trans ?_))
  exact congr($(S.liftCycles_i (ModuleCat.ofHom φ) (by ext w; exact h w)) w).symm

/-- The homology class of `w` vanishes exactly when `φ w` is a boundary. -/
theorem homologyClass_eq_zero_iff (w : W) : homologyClass φ h w = 0 ↔ ∃ y, S.f y = φ w := by
  obtain ⟨c, hc⟩ : ∃ c, S.iCycles c = φ w :=
    ⟨_, congr($(S.liftCycles_i (ModuleCat.ofHom φ) (by ext w; exact h w)) w)⟩
  have h1 : S.moduleCatHomologyIso.hom (S.homologyπ c) =
      Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles)
        (S.moduleCatCyclesIso.hom c) := congr($(S.π_moduleCatCyclesIso_hom) c)
  rw [← homologyπ_eq_homologyClass φ h hc, ← hc, ← map_eq_zero_iff S.moduleCatHomologyIso.hom.hom
    ((ModuleCat.mono_iff_injective S.moduleCatHomologyIso.hom).1 inferInstance)]
  refine (Eq.congr_left h1).trans ((Submodule.Quotient.mk_eq_zero _).trans
    (exists_congr fun y => Subtype.ext_iff.trans ?_))
  exact Eq.congr_right (congr($(S.moduleCatCyclesIso_hom_i) c))

/-- If every cycle comes from the family, then every homology class does. -/
theorem surjective_homologyClass (hs : ∀ x, S.g x = 0 → ∃ w, φ w = x) :
    Function.Surjective (homologyClass φ h) := by
  intro z
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance z
  obtain ⟨w, hw⟩ := hs (S.iCycles c) (congr($(S.iCycles_g) c))
  exact ⟨w, (homologyπ_eq_homologyClass φ h hw.symm).symm⟩

end Homology

variable {K : CochainComplex (ModuleCat.{v} R) ℤ} {F : ∀ n, ℤ → Submodule R (K.X n)}
  {r p p' l n m l' n' m' : ℤ}

/-- The boundaries of the page `r` in the filtration degree `p` are the sums of an element of degree
`p + 1` with differential in degree `p + r` and of the differential of an element of degree `p - r +
1`. -/
theorem mem_boundaries_iff_exists {x : K.X n} :
    x ∈ boundaries (K.d l n).hom (K.d n m).hom (F l) (F n) (F m) r p ↔
      ∃ u ∈ F n (p + 1), K.d n m u ∈ F m (p + r) ∧
        ∃ a ∈ F l (p - r + 1), K.d l n a ∈ F n p ∧ u + K.d l n a = x := by
  have h1 : p + 1 + (r - 1) = p + r := by ring
  have h2 : p - r + 1 + (r - 1) = p := by ring
  refine Submodule.mem_sup.trans ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu, hu'⟩, _, ⟨a, ⟨ha, ha'⟩, rfl⟩, h⟩
    exact ⟨u, hu, by simpa [h1] using hu', a, ha, by simpa [h2] using ha', h⟩
  · rintro ⟨u, hu, hu', a, ha, ha', h⟩
    exact ⟨u, ⟨hu, by simpa [h1] using hu'⟩, _, ⟨a, ⟨ha, by simpa [h2] using ha'⟩, rfl⟩, h⟩

/-- The cycles of a later page are cycles of an earlier one. -/
theorem cycles_le (hF : Antitone (F m)) {r' : ℤ} (hr : r ≤ r') :
    cycles (K.d n m).hom (F n) (F m) r' p ≤ cycles (K.d n m).hom (F n) (F m) r p :=
  fun _ hx => ⟨hx.1, hF (by lia) hx.2⟩

/-- The differential carries a cycle of the page `r` to a cycle in the filtration degree `p + r`. -/
theorem d_mem_cycles {z : K.X n} (hz : z ∈ cycles (K.d n m).hom (F n) (F m) r p) (hn : m = n')
    (hp : p + r = p') : K.d n n' z ∈ cycles (K.d n' m').hom (F n') (F m') r p' := by
  subst hn hp
  refine ⟨hz.2, ?_⟩
  have h : K.d m m' (K.d n m z) = 0 := congr($(K.d_comp_d n m m') z)
  change K.d m m' (K.d n m z) ∈ F m' (p + r + r)
  exact h ▸ zero_mem _

/-- The differential of a cycle up to the next filtration has class zero. -/
theorem d_mem_boundaries {w : K.X n} (hw : K.d n m w ∈ F m (p + (r + 1))) (hm : m = n')
    (hp : p + r = p') :
    K.d n n' w ∈ boundaries (K.d l' n').hom (K.d n' m').hom (F l') (F n') (F m') r p' := by
  subst hm hp
  refine mem_boundaries_iff_exists.2 ⟨K.d n m w, by rwa [add_assoc], ?_, 0, zero_mem _, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.d_comp_d]
    exact zero_mem _
  all_goals simp

/-- A class whose differential vanishes contains a cycle up to the next filtration. -/
theorem exists_sub_mem_boundaries (hF : Antitone (F n)) {z : K.X n}
    (hz : z ∈ cycles (K.d n m).hom (F n) (F m) r p) (hl : l' = n) (hm : m = n') (hp : p + r = p')
    (h : K.d n n' z ∈ boundaries (K.d l' n').hom (K.d n' m').hom (F l') (F n') (F m') r p') :
    ∃ w ∈ cycles (K.d n m).hom (F n) (F m) (r + 1) p,
      w - z ∈ boundaries (K.d l n).hom (K.d n m).hom (F l) (F n) (F m) r p := by
  subst hl hm hp
  obtain ⟨u, hu, -, a, ha, ha', hd⟩ := mem_boundaries_iff_exists.1 h
  have ha : a ∈ F l' (p + 1) := by rwa [add_sub_cancel_right] at ha
  refine ⟨z - a, ⟨sub_mem hz.1 (hF (by lia) ha), ?_⟩,
    mem_boundaries_iff_exists.2 ⟨-a, neg_mem ha, ?_, 0, zero_mem _, ?_, ?_⟩⟩
  · have : K.d l' m (z - a) = u := (map_sub _ _ _).trans (sub_eq_of_eq_add hd.symm)
    change K.d l' m (z - a) ∈ F m (p + (r + 1))
    rwa [this, ← add_assoc]
  · rw [map_neg]
    exact neg_mem ha'
  · simp
  · simp

/-- A cycle up to the next filtration has class zero in the next page exactly when its class in the
page is a differential. -/
theorem mem_boundaries_succ_iff (hFl : Antitone (F l)) (hFm : Antitone (F m)) {w : K.X n}
    (hw : w ∈ cycles (K.d n m).hom (F n) (F m) (r + 1) p) (hl : l' = l) (hn : n' = n)
    (hp : p' + r = p) :
    w ∈ boundaries (K.d l n).hom (K.d n m).hom (F l) (F n) (F m) (r + 1) p ↔
      ∃ b ∈ cycles (K.d l' n').hom (F l') (F n') r p',
        K.d l' n b - w ∈ boundaries (K.d l n).hom (K.d n m).hom (F l) (F n) (F m) r p := by
  subst hl hn hp
  have h1 : p' + r - (r + 1) + 1 = p' := by ring
  constructor
  · intro h
    obtain ⟨u, hu, hu', a, ha, ha', rfl⟩ := mem_boundaries_iff_exists.1 h
    refine ⟨a, ⟨by rwa [h1] at ha, ha'⟩,
      mem_boundaries_iff_exists.2 ⟨-u, neg_mem hu, ?_, 0, zero_mem _, ?_, ?_⟩⟩
    · rw [map_neg]
      exact neg_mem (hFm (by lia) hu')
    · simp
    · simp
  · rintro ⟨b, hb, h⟩
    obtain ⟨u, hu, -, a, ha, ha', hd⟩ := mem_boundaries_iff_exists.1 h
    have h0 (y : K.X l') : K.d n' m (K.d l' n' y) = 0 := congr($(K.d_comp_d l' n' m) y)
    have hu' : K.d n' m (-u) = K.d n' m w := by
      rw [eq_sub_of_add_eq hd]
      simp [h0]
    refine mem_boundaries_iff_exists.2 ⟨-u, neg_mem hu, ?_, b - a, sub_mem ?_ ?_, ?_, ?_⟩
    · rw [hu']
      exact hw.2
    · rw [h1]
      exact hb.1
    · exact hFl (by lia) ha
    · rw [map_sub]
      exact sub_mem hb.2 ha'
    · rw [map_sub, eq_sub_of_add_eq hd]
      abel

variable (K F)

/-- The term of the page `r` for three modules of the complex. -/
abbrev term (r p l n m : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (FilteredComplex.page (K.d l n).hom (K.d n m).hom (F l) (F n) (F m) r p)

/-- The term of a page depends on its indices alone. -/
theorem term_eq (r : ℤ) (hp : p = p') (hl : l = l') (hn : n = n') (hm : m = m') :
    term K F r p l n m = term K F r p' l' n' m' := by
  subst hp hl hn hm
  rfl

/-- The differential `FilteredComplex.pageDifferential` between two terms of the page `r`. -/
def differential (r : ℤ) (hp : p + r = p') (hl : n = l') (hn : m = n') :
    term K F r p l n m ⟶ term K F r p' l' n' m' :=
  ModuleCat.ofHom (pageDifferential (K.d l n).hom (K.d n m).hom (K.d m m').hom (F l) (F n) (F m)
    (F m') (congrArg ModuleCat.Hom.hom (K.d_comp_d l n m))
    (congrArg ModuleCat.Hom.hom (K.d_comp_d n m m')) r p) ≫ eqToHom (term_eq K F r hp hl hn rfl)

variable {K F}

/-- The differential of a page takes the class of a cycle `z` to the class of `d z`. -/
theorem differential_mk (hp : p + r = p') (hl : n = l') (hn : m = n')
    (z : cycles (K.d n m).hom (F n) (F m) r p) :
    differential K F r hp hl hn (l := l) (m' := m') (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨K.d n n' z, d_mem_cycles z.2 hn hp⟩ := by
  subst hp hl hn
  rfl

variable (K F)

/-- Two differentials of a page that follow each other compose to zero. -/
theorem differential_comp (r : ℤ) {p'' l'' n'' m'' : ℤ} (hp : p + r = p') (hl : n = l')
    (hn : m = n') (hp' : p' + r = p'') (hl' : n' = l'') (hn' : m' = n'') :
    differential K F r hp hl hn (l := l) (m' := m') ≫
      differential K F r hp' hl' hn' (m' := m'') = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : K.d n' n'' (K.d n n' z) = 0 := congr($(K.d_comp_d n n' n'') z)
  refine (congrArg (differential K F r hp' hl' hn') (differential_mk hp hl hn z)).trans
    ((differential_mk hp' hl' hn' _).trans ((Submodule.Quotient.mk_eq_zero _).2 ?_))
  change K.d n' n'' (K.d n n' z) ∈ boundaries _ _ _ _ _ _ _
  exact h ▸ zero_mem _

/-- The page `r` of the spectral sequence of a filtered complex. -/
def page (r : ℤ) :
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) where
  X s := term K F r s.1 (s.1 + s.2 - 1) (s.1 + s.2) (s.1 + s.2 + 1)
  d s t := if h : s + (r, 1 - r) = t then
    differential K F r (congrArg Prod.fst h) (by subst h; dsimp; ring) (by subst h; dsimp; ring)
    else 0
  shape s t h := dif_neg h
  d_comp_d' s t u (h : s + (r, 1 - r) = t) (h' : t + (r, 1 - r) = u) := by
    rw [dif_pos h, dif_pos h']
    exact differential_comp K F r _ _ _ _ _ _

/-- The differential of the class of `z` is the class of the differential of `z`. -/
theorem page_d_mk {s t : ℤ × ℤ} (h : s + (r, 1 - r) = t)
    (z : cycles (K.d (s.1 + s.2) (s.1 + s.2 + 1)).hom (F _) (F _) r s.1)
    (hz : K.d (s.1 + s.2) (t.1 + t.2) z ∈
      cycles (K.d (t.1 + t.2) (t.1 + t.2 + 1)).hom (F _) (F _) r t.1) :
    (page K F r).d s t (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨K.d (s.1 + s.2) (t.1 + t.2) z, hz⟩ := by
  have h0 : (page K F r).d s t = differential K F r (congrArg Prod.fst h)
    (by subst h; dsimp; ring) (by subst h; dsimp; ring) := dif_pos h
  rw [h0]
  exact differential_mk _ _ _ z

variable {K F} (hF : ∀ n, Antitone (F n))

/-- The class in a page of a cycle up to a later filtration. -/
def laterClass {r r' : ℤ} (hr : r ≤ r') (s : ℤ × ℤ) :
    cycles (K.d (s.1 + s.2) (s.1 + s.2 + 1)).hom (F _) (F _) r' s.1 →ₗ[R] (page K F r).X s :=
  Submodule.mkQ _ ∘ₗ Submodule.inclusion (cycles_le (hF _) hr)

/-- The class of a cycle up to a later filtration is a cycle of the page. -/
theorem d_laterClass {s t : ℤ × ℤ} (h : s + (r, 1 - r) = t)
    (w : cycles (K.d (s.1 + s.2) (s.1 + s.2 + 1)).hom (F _) (F _) (r + 1) s.1) :
    (page K F r).d s t (laterClass hF (by lia) s w) = 0 := by
  have h1 : s.1 + s.2 + 1 = t.1 + t.2 := by subst h; dsimp; ring
  refine (page_d_mk K F h _ (d_mem_cycles (cycles_le (hF _) (by lia) w.2) h1
    (congrArg Prod.fst h))).trans ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  exact d_mem_boundaries w.2.2 h1 (congrArg Prod.fst h)

/-- Every cycle of the page is the class of a cycle up to the next filtration. -/
theorem exists_laterClass_eq {s t : ℤ × ℤ} (h : s + (r, 1 - r) = t) {x : (page K F r).X s}
    (hx : (page K F r).d s t x = 0) : ∃ w, laterClass hF (by lia : r ≤ r + 1) s w = x := by
  have h1 : s.1 + s.2 + 1 = t.1 + t.2 := by subst h; dsimp; ring
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h2 := (Submodule.Quotient.mk_eq_zero _).1 ((page_d_mk K F h _ (d_mem_cycles z.2 h1
    (congrArg Prod.fst h))).symm.trans hx)
  obtain ⟨w, hw, hwz⟩ := exists_sub_mem_boundaries (hF _) z.2 (by lia) h1 (congrArg Prod.fst h) h2
  exact ⟨⟨w, hw⟩, (Submodule.Quotient.eq _).2 hwz⟩

/-- The class of a cycle up to the next filtration is a boundary of the page exactly when the cycle
is a boundary for the next page. -/
theorem exists_d_eq_laterClass_iff {s t : ℤ × ℤ} (h : t + (r, 1 - r) = s)
    (w : cycles (K.d (s.1 + s.2) (s.1 + s.2 + 1)).hom (F _) (F _) (r + 1) s.1) :
    (∃ y, (page K F r).d t s y = laterClass hF (by lia) s w) ↔
      (w : K.X _) ∈ boundaries (K.d (s.1 + s.2 - 1) (s.1 + s.2)).hom (K.d _ (s.1 + s.2 + 1)).hom
        (F _) (F _) (F _) (r + 1) s.1 := by
  have h1 : t.1 + t.2 + 1 = s.1 + s.2 := by subst h; dsimp; ring
  rw [mem_boundaries_succ_iff (hF _) (hF _) w.2 (by lia : t.1 + t.2 = s.1 + s.2 - 1) h1
    (congrArg Prod.fst h)]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h2 := (Submodule.Quotient.eq _).1 ((page_d_mk K F h _ (d_mem_cycles z.2 h1
      (congrArg Prod.fst h))).symm.trans hy)
    exact ⟨z, z.2, h2⟩
  · rintro ⟨b, hb, hbw⟩
    exact ⟨Submodule.Quotient.mk ⟨b, hb⟩, (page_d_mk K F h _ (d_mem_cycles hb h1
      (congrArg Prod.fst h))).trans ((Submodule.Quotient.eq _).2 hbw)⟩

/-- The bidegree of the differential leads from `s` to the next index. -/
theorem add_eq_next (r : ℤ) (s : ℤ × ℤ) :
    s + (r, 1 - r) = (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).next s :=
  (ComplexShape.next_eq' _ rfl).symm

/-- The bidegree of the differential leads from the previous index to `s`. -/
theorem prev_add_eq (r : ℤ) (s : ℤ × ℤ) :
    (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev s + (r, 1 - r) = s := by
  rw [ComplexShape.prev_eq' _ (sub_add_cancel s (r, 1 - r)), sub_add_cancel]

/-- The homology class in a page of a cycle up to the next filtration. -/
noncomputable def laterHomologyClass (r : ℤ) (s : ℤ × ℤ) :
    cycles (K.d (s.1 + s.2) (s.1 + s.2 + 1)).hom (F _) (F _) (r + 1) s.1 →ₗ[R]
      (page K F r).homology s :=
  homologyClass (S := (page K F r).sc s) (laterClass hF (by lia) s)
    (d_laterClass hF (add_eq_next r s))

/-- Every homology class of a page comes from a cycle up to the next filtration. -/
theorem surjective_laterHomologyClass (r : ℤ) (s : ℤ × ℤ) :
    Function.Surjective (laterHomologyClass (K := K) hF r s) :=
  surjective_homologyClass (S := (page K F r).sc s) _ _
    fun _ hx => exists_laterClass_eq hF (add_eq_next r s) hx

/-- A cycle up to the next filtration has homology class zero exactly when it is a boundary for the
next page. -/
theorem ker_laterHomologyClass (r : ℤ) (s : ℤ × ℤ) :
    (laterHomologyClass (K := K) hF r s).ker = (boundaries (K.d (s.1 + s.2 - 1) (s.1 + s.2)).hom
      (K.d _ (s.1 + s.2 + 1)).hom (F _) (F _) (F _) (r + 1) s.1).submoduleOf _ := by
  ext w
  exact (homologyClass_eq_zero_iff (S := (page K F r).sc s) _ _ w).trans
    (exists_d_eq_laterClass_iff hF (prev_add_eq r s) w)

/-- The homology of a page is the next page. -/
noncomputable def nextPageIso (r : ℤ) (s : ℤ × ℤ) :
    (page K F r).homology s ≅ (page K F (r + 1)).X s :=
  LinearEquiv.toModuleIso ((Submodule.quotEquivOfEq _ _ (ker_laterHomologyClass hF r s).symm).trans
    ((laterHomologyClass hF r s).quotKerEquivOfSurjective
      (surjective_laterHomologyClass hF r s))).symm

/-- The isomorphism with the next page keeps the classes of elements. -/
theorem nextPageIso_hom_homologyπ {s : ℤ × ℤ} {c : (page K F r).cycles s}
    {w : cycles (K.d (s.1 + s.2) (s.1 + s.2 + 1)).hom (F _) (F _) (r + 1) s.1}
    (hc : (page K F r).iCycles s c = laterClass hF (by lia) s w) :
    (nextPageIso hF r s).hom ((page K F r).homologyπ s c) = Submodule.Quotient.mk w := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact homologyπ_eq_homologyClass (S := (page K F r).sc s) _
    (d_laterClass hF (add_eq_next r s)) hc

/-- The spectral sequence of a filtered complex. -/
noncomputable def spectralSequence (r₀ : ℤ) :
    CohomologicalSpectralSequence (ModuleCat.{v} R) r₀ where
  page r _ := page K F r
  iso r _ s h _ := nextPageIso hF r s ≪≫ eqToIso (by subst h; rfl)

end FurtherNotions.FilteredPages
