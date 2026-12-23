/-
Parallel transport without monodromy for families of coherent data.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.AlongCurves
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocallyConstantCocycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Parallel transport of coherent data

Over every point of a space of parameters let there be data, each with an object of a category, and
coherent isomorphisms of the objects of any two data over one point.  If the objects and the
isomorphisms do not change along curves on which the data vary continuously, then over a vector
space of parameters all objects are identified with one object, coherently and without monodromy.
Only smooth curves are used, so that nothing has to be known about families with several
parameters but that continuous families of data exist near every parameter.

## Main definitions

* `FurtherTheory.FloerNaturality.CoherentFamily`: the data with their objects and isomorphisms.
* `FurtherTheory.FloerNaturality.CoherentFamily.IsPlot`: families of points of the space over
  which the data extend continuously.
* `FurtherTheory.FloerNaturality.CoherentFamily.IsTransport`: the identifications over a plot.
* `FurtherTheory.FloerNaturality.CoherentFamily.IsConeIso`: the identifications with the object over
  a base point when every point is joined to it by a plot.

## Main results

* `FurtherTheory.FloerNaturality.CoherentFamily.IsPlot.exists_isTransport`: identifications exist.
* `FurtherTheory.FloerNaturality.CoherentFamily.IsConeIso.eq_of_isContinuous`: along continuous data
  over a curve that contracts to the base point they are constant.
* `FurtherTheory.FloerNaturality.CoherentFamily.IsCoherentMap.comp_coneIso`: they are natural.
-/

open CategoryTheory Filter Topology
open scoped ContDiff

namespace FurtherTheory.FloerNaturality

/-- Data over the points of `M` with objects of `C` and coherent isomorphisms between the objects
of the data over one point, both locally constant along the curves of data that are continuous. -/
structure CoherentFamily (M : Type*) (C : Type*) [Category C] where
  /-- The data over a point. -/
  Datum : M → Type*
  /-- The object of a datum. -/
  obj : ∀ {X : M}, Datum X → C
  /-- The isomorphism of the objects of two data over one point. -/
  iso : ∀ {X : M} (r r' : Datum X), obj r ≅ obj r'
  /-- The isomorphisms are coherent. -/
  iso_trans : ∀ {X : M} (r r' r'' : Datum X), iso r r' ≪≫ iso r' r'' = iso r r''
  /-- The data over the points of a curve are continuous at the time `0`. -/
  IsContinuous : ∀ c : ℝ → M, (∀ t, Datum (c t)) → Prop
  /-- Along continuous data the isomorphisms are locally constant. -/
  eventually_iso_eq : ∀ {c : ℝ → M} {r r' : ∀ t, Datum (c t)}, IsContinuous c r →
    IsContinuous c r' → ∀ᶠ t in 𝓝 0, (⟨(obj (r t), obj (r' t)), iso (r t) (r' t)⟩ :
      Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(obj (r 0), obj (r' 0)), iso (r 0) (r' 0)⟩

namespace CoherentFamily

variable {M C : Type*} [Category C] (F : CoherentFamily M C) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Near every parameter the family `X` of points has data that are continuous along all smooth
curves of parameters. -/
def IsPlot (X : E → M) : Prop :=
  ∀ b₀, ∃ r : ∀ b, F.Datum (X b), ∀ᶠ b in 𝓝 b₀, ∀ c : ℝ → E, ContDiff ℝ ∞ c → c 0 = b →
    F.IsContinuous (fun t => X (c t)) fun t => r (c t)

variable {F} {X : E → M}

/-- Composites of equal isomorphisms from one object are equal, when the objects are only equal. -/
theorem sigma_trans_eq {A₀ A B A' B' : C} {s : A₀ ≅ A} {f : A ≅ B} {s' : A₀ ≅ A'} {f' : A' ≅ B'}
    (hs : (⟨A, s⟩ : Σ Z : C, A₀ ≅ Z) = ⟨A', s'⟩)
    (hf : (⟨(A, B), f⟩ : Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(A', B'), f'⟩) :
    (⟨B, s ≪≫ f⟩ : Σ Z : C, A₀ ≅ Z) = ⟨B', s' ≪≫ f'⟩ := by
  obtain ⟨rfl, hs⟩ := Sigma.mk.inj hs
  obtain ⟨h, hf⟩ := Sigma.mk.inj hf
  obtain rfl : B = B' := congrArg Prod.snd h
  rw [eq_of_heq hs, eq_of_heq hf]

variable {A₀ A₀' : C}

variable (F) in
/-- The isomorphisms `s` of the object `A₀` with those of all data over the points of the family
`X` are compatible with the isomorphisms over every point and locally constant along continuous
data. -/
structure IsTransport (X : E → M) (s : ∀ b (r : F.Datum (X b)), A₀ ≅ F.obj r) : Prop where
  trans_iso : ∀ b r r', s b r ≪≫ F.iso r r' = s b r'
  eventually_eq : ∀ (c : ℝ → E) (r : ∀ t, F.Datum (X (c t))), ContDiff ℝ ∞ c →
    F.IsContinuous (fun t => X (c t)) r → ∀ᶠ t in 𝓝 0,
      (⟨F.obj (r t), s (c t) (r t)⟩ : Σ Z : C, A₀ ≅ Z) = ⟨F.obj (r 0), s (c 0) (r 0)⟩

/-- **Parallel transport without monodromy.**  Over a vector space of parameters the objects of
all data are identified with one object. -/
theorem IsPlot.exists_isTransport [CompleteSpace E] (hX : F.IsPlot X) :
    ∃ (A₀ : C) (s : ∀ b (r : F.Datum (X b)), A₀ ≅ F.obj r), F.IsTransport X s := by
  choose r hr using hX
  set U : E → Set E := fun i => interior {b | ∀ c : ℝ → E, ContDiff ℝ ∞ c → c 0 = b →
    F.IsContinuous (fun t => X (c t)) fun t => r i (c t)}
  have hUmem : ∀ b, b ∈ U b := fun b => mem_interior_iff_mem_nhds.2 (hr b)
  have hU : ∀ {i b}, b ∈ U i → ∀ c : ℝ → E, ContDiff ℝ ∞ c → c 0 = b →
      F.IsContinuous (fun t => X (c t)) fun t => r i (c t) := fun h => interior_subset h
  obtain ⟨A₀, s, hs, hsc⟩ := exists_iso_of_locallyConstant (U := U) (fun i => isOpen_interior)
    (fun b => ⟨b, hUmem b⟩) (A := fun i b => F.obj (r i b))
    (fun i j b _ _ => F.iso (r i b) (r j b)) (fun i j b hi hj => by
      refine eventually_nhds_of_forall_curve fun c hc hcb => ?_
      subst hcb
      exact (F.eventually_iso_eq (hU hi c hc rfl) (hU hj c hc rfl)).mono fun t ht _ _ => ht)
    fun i j k b _ _ _ => F.iso_trans _ _ _
  have hsj : ∀ i b (hi : b ∈ U i) (q : F.Datum (X b)),
      s b b (hUmem b) ≪≫ F.iso (r b b) q = s i b hi ≪≫ F.iso (r i b) q := fun i b hi q => by
    rw [← hs i b b hi (hUmem b), Iso.trans_assoc, F.iso_trans]
  refine ⟨A₀, fun b q => s b b (hUmem b) ≪≫ F.iso (r b b) q,
    fun b q q' => by rw [Iso.trans_assoc, F.iso_trans], fun c q hc hq => ?_⟩
  have hcU : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U (c 0) :=
    hc.continuous.continuousAt.eventually (isOpen_interior.mem_nhds (hUmem (c 0)))
  filter_upwards [hcU, hc.continuous.continuousAt.eventually (hsc (c 0) (c 0) (hUmem (c 0))),
    F.eventually_iso_eq (hU (hUmem (c 0)) c hc rfl) hq] with t ht hst hft
  rw [hsj (c 0) (c t) ht (q t)]
  exact sigma_trans_eq (hst ht) hft

namespace IsTransport

variable {s : ∀ b (r : F.Datum (X b)), A₀ ≅ F.obj r} {s' : ∀ b (r : F.Datum (X b)), A₀' ≅ F.obj r}

/-- Identifications stay ones after a smooth change of the parameter. -/
theorem comp (hs : F.IsTransport X s) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : E' → E} (hγ : ContDiff ℝ ∞ γ) :
    F.IsTransport (fun b => X (γ b)) fun b r => s (γ b) r where
  trans_iso b := hs.trans_iso (γ b)
  eventually_eq c r hc hr := hs.eventually_eq (fun t => γ (c t)) r (hγ.comp hc) hr

/-- Any two identifications of the objects over a plot differ by one isomorphism. -/
theorem exists_trans_eq (hX : F.IsPlot X) [CompleteSpace E] (hs : F.IsTransport X s)
    (hs' : F.IsTransport X s') : ∃ e : A₀ ≅ A₀', ∀ b r, e ≪≫ s' b r = s b r := by
  choose r hr using hX
  have key : ∀ b (q q' : F.Datum (X b)),
      s b q ≪≫ (s' b q).symm = s b q' ≪≫ (s' b q').symm := fun b q q' => by
    rw [← hs.trans_iso b q q', ← hs'.trans_iso b q q']
    refine Iso.ext ?_
    simp
  have hloc : IsLocallyConstant fun b => s b (r b b) ≪≫ (s' b (r b b)).symm := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun b => ?_
    refine eventually_nhds_of_forall_curve fun c hc hcb => ?_
    subst hcb
    have hcont := (hr (c 0)).self_of_nhds c hc rfl
    filter_upwards [hs.eventually_eq c _ hc hcont, hs'.eventually_eq c _ hc hcont] with t ht ht'
    rw [key (c t) _ (r (c 0) (c t))]
    obtain ⟨h, h1⟩ := Sigma.mk.inj ht
    obtain ⟨-, h2⟩ := Sigma.mk.inj ht'
    revert h1 h2
    generalize s (c t) (r (c 0) (c t)) = a
    generalize s' (c t) (r (c 0) (c t)) = a'
    revert a a'
    rw [h]
    rintro a a' h1 h2
    rw [eq_of_heq h1, eq_of_heq h2]
  refine ⟨s 0 (r 0 0) ≪≫ (s' 0 (r 0 0)).symm, fun b q => ?_⟩
  rw [hloc.apply_eq_of_preconnectedSpace 0 b, key b _ q, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]

/-- The identification at the datum `r` over `Z`, where the family `X` takes the value `Z`. -/
def isoAt (s : ∀ b (r : F.Datum (X b)), A₀ ≅ F.obj r) (b : E) {Z : M} (h : X b = Z)
    (r : F.Datum Z) : A₀ ≅ F.obj r :=
  Eq.rec (motive := fun Z _ => ∀ r : F.Datum Z, A₀ ≅ F.obj r) (s b) h r

theorem isoAt_trans_iso (hs : F.IsTransport X s) (b : E) {Z : M} (h : X b = Z)
    (r r' : F.Datum Z) : isoAt s b h r ≪≫ F.iso r r' = isoAt s b h r' := by
  subst h
  exact hs.trans_iso b r r'

/-- Along continuous data over the values of the family the identifications are constant. -/
theorem isoAt_eq (hs : F.IsTransport X s) {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {c : ℝ → M}
    (h : ∀ t, X (γ t) = c t) {r : ∀ t, F.Datum (c t)}
    (hr : ∀ t₀, F.IsContinuous (fun t => c (t₀ + t)) fun t => r (t₀ + t)) (t t' : ℝ) :
    (⟨F.obj (r t), isoAt s (γ t) (h t) (r t)⟩ : Σ Z : C, A₀ ≅ Z) =
      ⟨F.obj (r t'), isoAt s (γ t') (h t') (r t')⟩ := by
  obtain rfl : c = fun t => X (γ t) := funext fun t => (h t).symm
  set f : ℝ → Σ Z : C, A₀ ≅ Z := fun t => ⟨F.obj (r t), s (γ t) (r t)⟩
  have hloc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    have h1 : ∀ᶠ t in 𝓝 0, f (t₀ + t) = f (t₀ + 0) := hs.eventually_eq (fun t => γ (t₀ + t)) _
      (hγ.comp (contDiff_const.add contDiff_id)) (hr t₀)
    have h2 : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 tendsto_id
    filter_upwards [h2.eventually h1] with t ht
    rwa [add_sub_cancel, add_zero] at ht
  exact hloc.apply_eq_of_preconnectedSpace t t'

end IsTransport

/-- The points `Z` are joined to the base point `X₀` by plots. -/
structure IsCone (F : CoherentFamily M C) (X₀ : M) (cone : M → ℝ → M) : Prop where
  zero : ∀ Z, cone Z 0 = X₀
  one : ∀ Z, cone Z 1 = Z
  isPlot : ∀ Z, F.IsPlot (cone Z)

/-- The isomorphisms `e` are the identifications along the plots from the base point. -/
def IsConeIso {X₀ : M} {cone : M → ℝ → M} (hcone : F.IsCone X₀ cone) (r₀ : F.Datum X₀)
    (e : ∀ Z (r : F.Datum Z), F.obj r₀ ≅ F.obj r) : Prop :=
  ∀ {A₀ : C} {Z : M} {s : ∀ b (r : F.Datum (cone Z b)), A₀ ≅ F.obj r},
    F.IsTransport (cone Z) s → ∀ r : F.Datum Z, IsTransport.isoAt s 0 (hcone.zero Z) r₀ ≪≫ e Z r =
      IsTransport.isoAt s 1 (hcone.one Z) r

/-- **Canonical identifications from a contraction.**  If every point is joined to a base point by
a plot, then the objects of all data are identified with that of a datum over the base point. -/
theorem IsCone.exists_isConeIso {X₀ : M} {cone : M → ℝ → M} (hcone : F.IsCone X₀ cone)
    (r₀ : F.Datum X₀) :
    ∃ e : ∀ Z (r : F.Datum Z), F.obj r₀ ≅ F.obj r, IsConeIso hcone r₀ e := by
  choose A s hs using fun Z => (hcone.isPlot Z).exists_isTransport
  refine ⟨fun Z r => (IsTransport.isoAt (s Z) 0 (hcone.zero Z) r₀).symm ≪≫
    IsTransport.isoAt (s Z) 1 (hcone.one Z) r, fun {A₀ Z s'} hs' r => ?_⟩
  obtain ⟨a, ha⟩ := (hs Z).exists_trans_eq (hcone.isPlot Z) hs'
  have key : ∀ (b : ℝ) {Y : M} (h : cone Z b = Y) (q : F.Datum Y),
      IsTransport.isoAt (s Z) b h q = a ≪≫ IsTransport.isoAt s' b h q := by
    rintro b _ rfl q
    exact (ha b q).symm
  beta_reduce
  rw [key, key]
  refine Iso.ext ?_
  simp

namespace IsConeIso

variable {X₀ : M} {cone : M → ℝ → M} {hcone : F.IsCone X₀ cone} {r₀ : F.Datum X₀}
  {e : ∀ Z (r : F.Datum Z), F.obj r₀ ≅ F.obj r}

/-- The identifications are compatible with the isomorphisms over every point. -/
theorem trans_iso (he : IsConeIso hcone r₀ e) {Z : M} (r r' : F.Datum Z) :
    e Z r ≪≫ F.iso r r' = e Z r' := by
  obtain ⟨A, s, hs⟩ := (hcone.isPlot Z).exists_isTransport
  have h1 := hs.isoAt_trans_iso 1 (hcone.one Z) r r'
  rw [← he hs r, ← he hs r', Iso.trans_assoc] at h1
  simpa using congrArg (fun f => (IsTransport.isoAt s 0 (hcone.zero Z) r₀).symm ≪≫ f) h1

/-- **No monodromy.**  Along continuous data over a curve of points whose contraction is a plot the
identifications are constant. -/
theorem eq_of_isContinuous (he : IsConeIso hcone r₀ e)
    (hr₀ : F.IsContinuous (fun _ => X₀) fun _ => r₀) {c : ℝ → M} {r : ∀ t, F.Datum (c t)}
    (hc : F.IsPlot fun b : ℝ × ℝ => cone (c b.1) b.2)
    (hr : ∀ t₀, F.IsContinuous (fun t => c (t₀ + t)) fun t => r (t₀ + t)) (t t' : ℝ) :
    (⟨F.obj (r t), e (c t) (r t)⟩ : Σ Z : C, F.obj r₀ ≅ Z) =
      ⟨F.obj (r t'), e (c t') (r t')⟩ := by
  obtain ⟨B, s, hs⟩ := hc.exists_isTransport
  have hline : ∀ u : ℝ, e (c u) (r u) = (IsTransport.isoAt s (u, 0) (hcone.zero (c u)) r₀).symm ≪≫
      IsTransport.isoAt s (u, 1) (hcone.one (c u)) (r u) := fun u => by
    have h1 := he (hs.comp (γ := fun b : ℝ => (u, b)) (contDiff_const.prodMk contDiff_id)) (r u)
    have key : ∀ (b : ℝ) {Y : M} (h : cone (c u) b = Y) (q : F.Datum Y),
        IsTransport.isoAt (X := cone (c u)) (fun b q => s (u, b) q) b h q =
          IsTransport.isoAt s (u, b) h q := by
      rintro b _ rfl q
      rfl
    rw [key, key] at h1
    rw [← h1, Iso.symm_self_id_assoc]
  have h2 := hs.isoAt_eq (γ := fun u => (u, 0)) (contDiff_id.prodMk contDiff_const)
    (fun u => hcone.zero (c u)) (r := fun _ => r₀) (fun _ => hr₀) t t'
  have h3 := hs.isoAt_eq (γ := fun u => (u, 1)) (contDiff_id.prodMk contDiff_const)
    (fun u => hcone.one (c u)) hr t t'
  rw [hline t, hline t', eq_of_heq (Sigma.mk.inj h2).2]
  exact congrArg (fun p : Σ Z : C, B ≅ Z =>
    (⟨p.1, (IsTransport.isoAt s (t', 0) (hcone.zero (c t')) r₀).symm ≪≫ p.2⟩ :
      Σ Z : C, F.obj r₀ ≅ Z)) h3

end IsConeIso

variable (F) in
/-- The morphisms `f` from the objects of `F` to those of `G` over every point are compatible with
the isomorphisms over the point and locally constant along continuous data. -/
structure IsCoherentMap (G : CoherentFamily M C)
    (f : ∀ Z (r : F.Datum Z) (q : G.Datum Z), F.obj r ⟶ G.obj q) : Prop where
  iso_comp : ∀ Z (r r' : F.Datum Z) (q : G.Datum Z), (F.iso r r').hom ≫ f Z r' q = f Z r q
  comp_iso : ∀ Z (r : F.Datum Z) (q q' : G.Datum Z), f Z r q ≫ (G.iso q q').hom = f Z r q'
  eventually_eq : ∀ {c : ℝ → M} {r : ∀ t, F.Datum (c t)} {q : ∀ t, G.Datum (c t)},
    F.IsContinuous c r → G.IsContinuous c q → ∀ᶠ t in 𝓝 0,
      (⟨(F.obj (r t), G.obj (q t)), f (c t) (r t) (q t)⟩ : Σ Z : C × C, Z.1 ⟶ Z.2) =
        ⟨(F.obj (r 0), G.obj (q 0)), f (c 0) (r 0) (q 0)⟩

/-- **The canonical identifications are natural.** -/
theorem IsCoherentMap.comp_coneIso {G : CoherentFamily M C}
    {f : ∀ Z (r : F.Datum Z) (q : G.Datum Z), F.obj r ⟶ G.obj q} (hf : F.IsCoherentMap G f)
    {X₀ : M} {cone : M → ℝ → M} {hF : F.IsCone X₀ cone} {hG : G.IsCone X₀ cone} {r₀ : F.Datum X₀}
    {q₀ : G.Datum X₀} {e : ∀ Z (r : F.Datum Z), F.obj r₀ ≅ F.obj r}
    {e' : ∀ Z (q : G.Datum Z), G.obj q₀ ≅ G.obj q} (he : IsConeIso hF r₀ e)
    (he' : IsConeIso hG q₀ e') (Z : M) (r : F.Datum Z) (q : G.Datum Z) :
    (e Z r).hom ≫ f Z r q = f X₀ r₀ q₀ ≫ (e' Z q).hom := by
  obtain ⟨A, s, hs⟩ := (hF.isPlot Z).exists_isTransport
  obtain ⟨A', s', hs'⟩ := (hG.isPlot Z).exists_isTransport
  choose r₁ hr₁ using hF.isPlot Z
  choose q₁ hq₁ using hG.isPlot Z
  have key : ∀ b (x y : F.Datum (cone Z b)) (x' y' : G.Datum (cone Z b)),
      (s b x).hom ≫ f _ x x' ≫ (s' b x').inv = (s b y).hom ≫ f _ y y' ≫ (s' b y').inv :=
    fun b x y x' y' => by
      rw [← hs.trans_iso b x y, ← hs'.trans_iso b x' y', ← hf.iso_comp _ x y x',
        ← hf.comp_iso _ y x' y']
      simp
  have hloc : IsLocallyConstant fun b =>
      (s b (r₁ b b)).hom ≫ f _ (r₁ b b) (q₁ b b) ≫ (s' b (q₁ b b)).inv := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun b => ?_
    refine eventually_nhds_of_forall_curve fun c hc hcb => ?_
    subst hcb
    have h1 := (hr₁ (c 0)).self_of_nhds c hc rfl
    have h2 := (hq₁ (c 0)).self_of_nhds c hc rfl
    filter_upwards [hs.eventually_eq c _ hc h1, hs'.eventually_eq c _ hc h2,
      hf.eventually_eq h1 h2] with t ht ht' hft
    rw [key (c t) _ (r₁ (c 0) (c t)) _ (q₁ (c 0) (c t))]
    obtain ⟨h3, h4⟩ := Sigma.mk.inj ht
    obtain ⟨h5, h6⟩ := Sigma.mk.inj ht'
    obtain ⟨-, h7⟩ := Sigma.mk.inj hft
    revert h4 h6 h7
    generalize s (c t) (r₁ (c 0) (c t)) = a
    generalize s' (c t) (q₁ (c 0) (c t)) = a'
    generalize f _ (r₁ (c 0) (c t)) (q₁ (c 0) (c t)) = g
    revert a a' g
    rw [h3, h5]
    rintro a a' g h4 h6 h7
    rw [eq_of_heq h4, eq_of_heq h6, eq_of_heq h7]
  have hconst : ∀ (b : ℝ) {Y : M} (h : cone Z b = Y) (x : F.Datum Y) (x' : G.Datum Y),
      (IsTransport.isoAt s b h x).hom ≫ f Y x x' ≫ (IsTransport.isoAt s' b h x').inv =
        (s 0 (r₁ 0 0)).hom ≫ f _ (r₁ 0 0) (q₁ 0 0) ≫ (s' 0 (q₁ 0 0)).inv := by
    rintro b _ rfl x x'
    rw [← hloc.apply_eq_of_preconnectedSpace b 0]
    exact key b _ _ _ _
  have h1 := (hconst 1 (hF.one Z) r q).trans (hconst 0 (hF.zero Z) r₀ q₀).symm
  rw [← he hs r, ← he' hs' q] at h1
  simpa using congrArg (fun g => (IsTransport.isoAt s 0 (hF.zero Z) r₀).inv ≫ g ≫
    (IsTransport.isoAt s' 0 (hG.zero Z) q₀).hom ≫ (e' Z q).hom) h1

end CoherentFamily

end FurtherTheory.FloerNaturality
