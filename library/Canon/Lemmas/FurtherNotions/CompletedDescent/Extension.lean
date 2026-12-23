/-
Weiss descent of extensions.
-/
import Canon.Lemmas.FieldTheory.WeissDescentReduction

/-!
# Weiss descent of extensions

In a short exact sequence of complexes a map is a quasi-isomorphism in the middle if it is one on
both ends.  So complexes of series satisfy descent for Weiss covers when they are extensions, finite
index by index, of complexes that do.

## Main results

* `IsQuasiIsoOn.of_extension`: the five lemma for quasi-isomorphisms.
* `SeriesDescent.IsSummableComplex.truncation`: truncated series.
* `satisfiesSeriesDescent_of_extension`: descent for extensions.
-/

open TopologicalSpace

universe u u' v v' w

/-- The complex with pieces `C` is an **extension** of the one with pieces `C₀` by the one with
pieces `C'`: there is an additive map `π` onto `C₀` whose kernel is the image of an injective
endomorphism `s`. -/
structure IsComplexOn.IsExtension {A A₀ : Type*} [AddCommGroup A] [AddCommGroup A₀]
    (C' C : ℤ → Set A) (d : ℤ → A → A) (C₀ : ℤ → Set A₀) (d₀ : ℤ → A₀ → A₀) (s : A →+ A)
    (π : A → A₀) : Prop where
  /-- The pieces form a complex. -/
  complex : IsComplexOn C d
  /-- The endomorphism has values in the extension. -/
  shift_mem : ∀ m, ∀ a ∈ C' m, s a ∈ C m
  /-- It commutes with the differential. -/
  shift_d : ∀ m, ∀ a ∈ C' m, d m (s a) = s (d m a)
  /-- It is injective. -/
  shift_injective : Function.Injective s
  /-- The map onto the quotient keeps the degree. -/
  map_mem : ∀ m, ∀ a ∈ C m, π a ∈ C₀ m
  /-- It is additive. -/
  map_sub : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, π (a - b) = π a - π b
  /-- It commutes with the differentials. -/
  map_d : ∀ m, ∀ a ∈ C m, π (d m a) = d₀ m (π a)
  /-- Its kernel is the image of the other end. -/
  map_eq_zero_iff : ∀ m, ∀ a ∈ C m, π a = 0 ↔ ∃ b ∈ C' m, a = s b
  /-- It is onto. -/
  exists_lift : ∀ m, ∀ y ∈ C₀ m, ∃ a ∈ C m, π a = y

/-- **The five lemma** for quasi-isomorphisms: a map of extensions is a quasi-isomorphism if it is
one on both ends. -/
theorem IsQuasiIsoOn.of_extension {A A₀ B B₀ : Type*} [AddCommGroup A] [AddCommGroup A₀]
    [AddCommGroup B] [AddCommGroup B₀] {C' C : ℤ → Set A} {dC : ℤ → A → A} {C₀ : ℤ → Set A₀}
    {dC₀ : ℤ → A₀ → A₀} {D' D : ℤ → Set B} {dD : ℤ → B → B} {D₀ : ℤ → Set B₀}
    {dD₀ : ℤ → B₀ → B₀} {f : A → B} {f₀ : A₀ → B₀} {sC : A →+ A} {sD : B →+ B} {πC : A → A₀}
    {πD : B → B₀} (hC : IsComplexOn.IsExtension C' C dC C₀ dC₀ sC πC)
    (hD : IsComplexOn.IsExtension D' D dD D₀ dD₀ sD πD) (hf : ∀ m, ∀ c ∈ C m, f c ∈ D m)
    (hfsub : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, f (a - b) = f a - f b)
    (hfd : ∀ m, ∀ c ∈ C m, f (dC m c) = dD m (f c)) (hfs : ∀ m, ∀ c ∈ C' m, f (sC c) = sD (f c))
    (hfπ : ∀ m, ∀ c ∈ C m, πD (f c) = f₀ (πC c)) (h' : IsQuasiIsoOn C' dC D' dD f)
    (h₀ : IsQuasiIsoOn C₀ dC₀ D₀ dD₀ f₀) : IsQuasiIsoOn C dC D dD f := by
  have hC0 : πC 0 = 0 := by
    simpa using hC.map_sub 0 0 (hC.complex.zero_mem 0) 0 (hC.complex.zero_mem 0)
  have hD0 : πD 0 = 0 := by
    simpa using hD.map_sub 0 0 (hD.complex.zero_mem 0) 0 (hD.complex.zero_mem 0)
  refine ⟨hC.complex, hD.complex, hf, hfsub, hfd, fun m x hx hdx => ?_,
    fun m c hc hdc y hy hcy => ?_⟩
  · -- a cocycle of the quotient, lifted
    obtain ⟨c₀, hc₀, hdc₀, y₀, hy₀, e₀⟩ := h₀.exists_cocycle m (πD x) (hD.map_mem m x hx) (by
      rw [← hD.map_d m x hx, hdx, hD0])
    obtain ⟨c, hc, rfl⟩ := hC.exists_lift m c₀ hc₀
    obtain ⟨y, hy, rfl⟩ := hD.exists_lift (m - 1) y₀ hy₀
    have hfc := hf m c hc
    have hfx := hD.complex.sub_mem m _ hfc x hx
    have hdy := hD.complex.d_pred_mem hy
    obtain ⟨c', hc', ec⟩ := (hC.map_eq_zero_iff (m + 1) (dC m c) (hC.complex.d_mem m c hc)).1 (by
      rw [hC.map_d m c hc, hdc₀])
    obtain ⟨x', hx', ex⟩ := (hD.map_eq_zero_iff m (f c - x - dD (m - 1) y)
      (hD.complex.sub_mem m _ hfx _ hdy)).1 (by
        rw [hD.map_sub m _ hfx _ hdy, hD.map_sub m _ hfc x hx, hfπ m c hc, hD.map_d _ y hy, e₀,
          sub_self])
    -- its boundary is the image of a cocycle with exact image
    have hdc' : dC (m + 1) c' = 0 := hC.shift_injective (by
      rw [← hC.shift_d _ c' hc', ← ec, hC.complex.d_d m c hc, map_zero])
    have hfc' : f c' = dD m x' := hD.shift_injective (by
      rw [← hfs _ c' hc', ← ec, hfd m c hc, ← hD.shift_d m x' hx', ← ex,
        hD.complex.d_sub m _ hfx _ hdy, hD.complex.d_sub m _ hfc x hx, hdx,
        hD.complex.d_d_pred hy, sub_zero, sub_zero])
    obtain ⟨b', hb', eb⟩ := h'.exists_primitive (m + 1) c' hc' hdc' x'
      (by rwa [add_sub_cancel_right]) (by rwa [add_sub_cancel_right])
    rw [add_sub_cancel_right] at hb' eb
    have hfb' := h'.map_mem m b' hb'
    obtain ⟨c₂, hc₂, hdc₂, y₂, hy₂, e₂⟩ := h'.exists_cocycle m (f b' - x')
      (h'.target.sub_mem m _ hfb' x' hx') (by
        rw [h'.target.d_sub m _ hfb' x' hx', ← h'.map_d m b' hb', eb, hfc', sub_self])
    have hbc := h'.source.sub_mem m b' hb' c₂ hc₂
    have hs := hC.shift_mem m _ hbc
    have hs' := hD.shift_mem _ y₂ hy₂
    refine ⟨c - sC (b' - c₂), hC.complex.sub_mem m c hc _ hs, ?_, y + sD y₂,
      hD.complex.add_mem hy hs', ?_⟩
    · rw [hC.complex.d_sub m c hc _ hs, hC.shift_d m _ hbc, h'.source.d_sub m b' hb' c₂ hc₂, eb,
        hdc₂, sub_zero, ec, sub_self]
    · rw [hfsub m c hc _ hs, hfs m _ hbc, h'.map_sub m b' hb' c₂ hc₂, hD.complex.map_add hy hs',
        hD.shift_d _ y₂ hy₂, ← e₂, sD.map_sub, sD.map_sub, sD.map_sub, ← ex]
      abel
  · -- a primitive in the quotient, corrected by a cocycle and lifted
    have hfc := hf m c hc
    obtain ⟨b₀, hb₀, eb₀⟩ := h₀.exists_primitive m (πC c) (hC.map_mem m c hc)
      (by rw [← hC.map_d m c hc, hdc, hC0]) (πD y) (hD.map_mem _ y hy)
      (by rw [← hfπ m c hc, hcy, hD.map_d _ y hy])
    have hfb₀ := h₀.map_mem _ b₀ hb₀
    have hπy := hD.map_mem _ y hy
    obtain ⟨c₀, hc₀, hdc₀, z₀, hz₀, ez₀⟩ := h₀.exists_cocycle (m - 1) (f₀ b₀ - πD y)
      (h₀.target.sub_mem _ _ hfb₀ _ hπy) (by
        rw [h₀.target.d_sub _ _ hfb₀ _ hπy, ← h₀.map_d _ b₀ hb₀, eb₀, ← hfπ m c hc, hcy,
          hD.map_d _ y hy, sub_self])
    obtain ⟨b, hb, ebc⟩ := hC.exists_lift (m - 1) (b₀ - c₀) (h₀.source.sub_mem _ b₀ hb₀ c₀ hc₀)
    obtain ⟨z, hz, rfl⟩ := hD.exists_lift (m - 1 - 1) z₀ hz₀
    have hdb := hC.complex.d_pred_mem hb
    have hfb := hf _ b hb
    have hdz := hD.complex.d_pred_mem hz
    have hyb := hD.complex.sub_mem _ y hy _ hfb
    obtain ⟨c', hc', ec⟩ := (hC.map_eq_zero_iff m (c - dC (m - 1) b)
      (hC.complex.sub_mem m c hc _ hdb)).1 (by
        rw [hC.map_sub m c hc _ hdb, hC.map_d _ b hb, ebc, h₀.source.d_sub _ b₀ hb₀ c₀ hc₀, eb₀,
          hdc₀, sub_zero, sub_self])
    obtain ⟨y', hy', ey⟩ := (hD.map_eq_zero_iff (m - 1) (y - f b - dD (m - 1 - 1) z)
      (hD.complex.sub_mem _ _ hyb _ hdz)).1 (by
        rw [hD.map_sub _ _ hyb _ hdz, hD.map_sub _ y hy _ hfb, hfπ _ b hb, ebc,
          h₀.map_sub _ b₀ hb₀ c₀ hc₀, hD.map_d _ z hz, ← ez₀]
        abel)
    -- the rest comes from the other end, where it is exact
    obtain ⟨b', hb', eb'⟩ := h'.exists_primitive m c' hc' (hC.shift_injective (by
        rw [← hC.shift_d m c' hc', ← ec, hC.complex.d_sub m c hc _ hdb, hdc,
          hC.complex.d_d_pred hb, sub_zero, map_zero])) y' hy' (hD.shift_injective (by
        rw [← hfs m c' hc', ← ec, hfsub m c hc _ hdb, hcy, hfd _ b hb, ← hD.shift_d _ y' hy',
          ← ey, hD.complex.d_sub _ _ hyb _ hdz, hD.complex.d_sub _ y hy _ hfb,
          hD.complex.d_d_pred hz, sub_zero]))
    have hs := hC.shift_mem _ b' hb'
    refine ⟨b + sC b', hC.complex.add_mem hb hs, ?_⟩
    rw [hC.complex.map_add hb hs, hC.shift_d _ b' hb', eb', ← ec, add_sub_cancel]

/-- The series with zero coefficients at the indices with the property `r` form complexes with sums,
if the differential keeps them. -/
theorem SeriesDescent.IsSummableComplex.truncation {X : Type w} [TopologicalSpace X] {α : Type u}
    {P : α → Type v} [∀ a, AddCommGroup (P a)] {S : Opens X → ℤ → Set (∀ a, P a)}
    {d : (∀ a, P a) → ∀ a, P a} {dep : α → Finset α} (hS : IsSummableComplex S d dep) {r : α → Prop}
    (hr : ∀ U q, ∀ x ∈ S U q, (∀ a, r a → x a = 0) → ∀ a, r a → d x a = 0) :
    IsSummableComplex (fun U q => {x ∈ S U q | ∀ a, r a → x a = 0}) d dep where
  complex U :=
    { zero_mem := fun q => ⟨(hS.complex U).zero_mem q, fun _ _ => rfl⟩
      sub_mem := fun q x hx y hy => ⟨(hS.complex U).sub_mem q x hx.1 y hy.1, fun a ha => by
        rw [Pi.sub_apply, hx.2 a ha, hy.2 a ha, sub_zero]⟩
      d_mem := fun q x hx => ⟨(hS.complex U).d_mem q x hx.1, hr U q x hx.1 hx.2⟩
      d_sub := fun q x hx y hy => (hS.complex U).d_sub q x hx.1 y hy.1
      d_d := fun q x hx => (hS.complex U).d_d q x hx.1 }
  mono h q _ hx := ⟨hS.mono h q hx.1, hx.2⟩
  d_dep U q x hx := hS.d_dep U q x hx.1
  sum_mem U q J x hx hfin := ⟨hS.sum_mem U q J x (fun j => (hx j).1) hfin, fun a ha =>
    finsum_eq_zero_of_forall_eq_zero fun j => (hx j).2 a ha⟩
  d_sum U q J x hx := hS.d_sum U q J x fun j => (hx j).1

open SeriesDescent in
open WeissDescent (CechFamily) in
/-- **Descent for extensions.**  Complexes of series satisfy descent for Weiss covers if they are
extensions of complexes that do, when all maps and the lifts are finite index by index. -/
theorem satisfiesSeriesDescent_of_extension {X : Type w} [TopologicalSpace X] {α : Type u}
    {β : Type u'} {P : α → Type v} {P₀ : β → Type v'} [∀ a, AddCommGroup (P a)]
    [∀ b, AddCommGroup (P₀ b)] {S' S : Opens X → ℤ → Set (∀ a, P a)}
    {S₀ : Opens X → ℤ → Set (∀ b, P₀ b)} {d : (∀ a, P a) → ∀ a, P a}
    {d₀ : (∀ b, P₀ b) → ∀ b, P₀ b} {shift : (∀ a, P a) →+ ∀ a, P a}
    {π : (∀ a, P a) → ∀ b, P₀ b} {dep : α → Finset α} {dep₀ : β → Finset α}
    {depShift depUnshift : α → Finset α} {depLift : α → Finset β}
    (hS' : IsSummableComplex S' d dep) (hS : IsSummableComplex S d dep)
    (hπ : ∀ U q, ∀ x ∈ S U q, π x ∈ S₀ U q ∧ π (d x) = d₀ (π x) ∧
      ∀ y ∈ S U q, π (x + y) = π x + π y)
    (hπ₀ : ∀ U q, ∀ x ∈ S U q, ∀ b, (∀ a ∈ dep₀ b, x a = 0) → π x b = 0)
    (hshift : ∀ U q, ∀ x ∈ S' U q, shift x ∈ S U q ∧ d (shift x) = shift (d x))
    (hdepShift : ∀ x a, (∀ b ∈ depShift a, x b = 0) → shift x a = 0)
    (hunshift : ∀ x a, (∀ b ∈ depUnshift a, shift x b = 0) → x a = 0)
    (hker : ∀ U q, ∀ x ∈ S U q, π x = 0 ↔ ∃ y ∈ S' U q, x = shift y)
    (hlift : ∀ U q, ∀ y ∈ S₀ U q, ∃ x ∈ S U q, π x = y ∧
      ∀ a, (∀ b ∈ depLift a, y b = 0) → x a = 0)
    (h' : SatisfiesSeriesDescent S' d) (h₀ : SatisfiesSeriesDescent S₀ d₀) :
    SatisfiesSeriesDescent S d := by
  intro U ι V hV
  have hinj : Function.Injective shift := fun x y h => funext fun a =>
    sub_eq_zero.1 (hunshift (x - y) a fun b _ => by rw [map_sub, h, sub_self]; rfl)
  have hπsub : ∀ U q, ∀ x ∈ S U q, ∀ y ∈ S U q, π (x - y) = π x - π y := fun U q x hx y hy => by
    have h := (hπ U q _ ((hS.complex U).sub_mem q x hx y hy)).2.2 y hy
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  have hD : IsComplexOn.IsExtension (S' U) (S U) (fun _ => d) (S₀ U) (fun _ => d₀) shift π :=
    { complex := hS.complex U
      shift_mem := fun q x hx => (hshift U q x hx).1
      shift_d := fun q x hx => (hshift U q x hx).2
      shift_injective := hinj
      map_mem := fun q x hx => (hπ U q x hx).1
      map_sub := hπsub U
      map_d := fun q x hx => (hπ U q x hx).2.1
      map_eq_zero_iff := hker U
      exists_lift := fun q y hy => (hlift U q y hy).imp fun x h => ⟨h.1, h.2.1⟩ }
  let shiftC : CechFamily (∀ a, P a) ι →+ CechFamily (∀ a, P a) ι :=
    AddMonoidHom.mk' (fun c p i => shift (c p i)) fun c c' =>
      funext fun p => funext fun i => map_add shift _ _
  have hshiftC := fun {m} {c : CechFamily (∀ a, P a) ι} (hc : IsCechCochain S' V m c) =>
    isCechCochain_map hS' (G := shift) (S' := S) (d' := d)
      (fun U q x hx => ⟨(hshift U q x hx).1, (hshift U q x hx).2.symm,
        fun y _ => map_add shift x y⟩) (fun _ _ x _ => hdepShift x) hc
  have hπC := fun {m} {c : CechFamily (∀ a, P a) ι} (hc : IsCechCochain S V m c) =>
    isCechCochain_map hS (G := π) (S' := S₀) (d' := d₀) hπ hπ₀ hc
  have hC : IsComplexOn.IsExtension (fun m => {c | IsCechCochain S' V m c})
      (fun m => {c | IsCechCochain S V m c}) (fun m => cechDifferential d m)
      (fun m => {c | IsCechCochain S₀ V m c}) (fun m => cechDifferential d₀ m) shiftC
      fun c p i => π (c p i) :=
    { complex := isComplexOn_cech hS
      shift_mem := fun m c hc => (hshiftC hc).1
      shift_d := fun m c hc => (hshiftC hc).2.symm
      shift_injective := fun c c' h => funext fun p => funext fun i =>
        hinj (congrFun (congrFun h p) i)
      map_mem := fun m c hc => (hπC hc).1
      map_sub := fun m c hc c' hc' => funext fun p => funext fun i =>
        hπsub _ _ _ (hc.1 p i) _ (hc'.1 p i)
      map_d := fun m c hc => (hπC hc).2
      map_eq_zero_iff := fun m c hc => by
        refine ⟨fun h => ?_, fun ⟨e, he, h⟩ => funext fun p => funext fun i =>
          (hker _ _ _ (hc.1 p i)).2 ⟨e p i, he.1 p i, congrFun (congrFun h p) i⟩⟩
        choose e he hce using fun p i => (hker _ _ _ (hc.1 p i)).1 (congrFun (congrFun h p) i)
        refine ⟨e, ⟨he, fun a => (finite_exists_mem hc (depUnshift a)).subset fun σ hσ => ?_⟩,
          funext fun p => funext fun i => hce p i⟩
        by_contra hne
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not, hce] at hne
        exact hσ (hunshift _ a hne)
      exists_lift := fun m c hc => by
        choose e he hec hev using fun p i => hlift _ _ _ (hc.1 p i)
        refine ⟨e, ⟨he, fun a => ?_⟩, funext fun p => funext fun i => hec p i⟩
        refine (finite_exists_mem hc (depLift a)).subset fun σ hσ => ?_
        by_contra h
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
        exact hσ (hev σ.1 σ.2 a h) }
  have haug := fun {m} {c : CechFamily (∀ a, P a) ι} (hc : IsCechCochain S V m c) =>
    cechAugmentation_map hS hV.1 hc
  refine IsQuasiIsoOn.of_extension hC hD (fun m c hc => (haug hc).1)
    (fun m c hc c' hc' => (haug hc).2.2 c' hc') (fun m c hc => (haug hc).2.1)
    (fun m c hc => funext fun a => ?_) (fun m c hc => funext fun b => ?_) (h' U ι V hV)
    (h₀ U ι V hV)
  · exact (map_finsum_apply (T := Set.univ) trivial (fun _ _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ _ => map_add shift _ _) (fun y _ => hdepShift y)
      (fun _ => trivial) (finite_single hc) a).symm
  · exact map_finsum_apply ((hS.complex U).zero_mem m)
      (fun x hx y hy => (hS.complex U).add_mem hx hy) (hS.sum_mem U m ι)
      (fun x hx => (hπ U m x hx).2.2) (hπ₀ U m) (single_mem hS hV.1 hc) (finite_single hc) b
