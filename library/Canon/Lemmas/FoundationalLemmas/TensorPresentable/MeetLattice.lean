import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.NerveCompactness
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.MeetFamiliesFrame
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.HomSpaceNerveSmall
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveColimitExists
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sets.Opens
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Colimits and compact objects in complete lattices with the meet as tensor product

The underlying infinity-category of the finite families of elements of a complete lattice, with
the meet as tensor product, is the nerve of the lattice.  It has all small colimits.  If the
lattice has fewer than `κ` elements, every object is `κ`-compact and so a small set of
`κ`-compact objects generates.  In a frame the meet with an object preserves all small colimits;
in a distributive lattice it preserves those of diagrams with finitely many objects, and no
more.  In the frame of open sets of sequences in an uncountable discrete space no object but the
least is `ℵ₁`-compact, so `ℵ₁`-compact objects do not generate.

The statements are about the clauses of presentability and not about the predicates built from
them, so they apply to every variant of those predicates.

## Main results

* `generators_underlying_of_mk_lt`: generation by compact objects, for few elements.
* `preservesSmallColimits_of_frame`, `mapsToColimit_of_finite`: what the meet preserves.
* `not_generators_underlying_opens`: `ℵ₁`-compact open sets do not generate.
* `exists_not_preservesSmallColimits_countableLattice`: a distributive lattice that is no frame.
-/

universe w u

open CategoryTheory Simplicial SSet Opposite
open scoped Cardinal

noncomputable section

namespace FoundationalLemmas.TensorPresentable

open InfinityCat

/-- A symmetric monoidal infinity-category has tensor functors: the map with the prescribed
coordinates, an inverse of the Segal equivalence and a functor of the fold map compose to one. -/
theorem exists_isTensorFunctor {C : SSet.{u}} (p : C ⟶ NFin.{u}) [IsSymmetricMonoidal p]
    (n : ℕ) (i : Fin n) (V : {j : Fin n // j ≠ i} → (underlying p : SSet.{u}) _⦋0⦌) :
    ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor p (NFin.rho n) (NFin.fold n) i V G := by
  obtain ⟨F, hF, -, -, E, -, hE⟩ := IsSymmetricMonoidal.segal (p := p) n
  obtain ⟨T, hT⟩ := (IsSymmetricMonoidal.isCoCartesianFibration
    (p := p)).exists_isAssociatedFunctor (NFin.fold n)
  let M : (underlying p : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin n => (fibre p (NFin.pt 1) : SSet.{u}) :=
    Limits.Pi.lift fun j => if h : j = i then 𝟙 _ else const (V ⟨j, h⟩)
  have hM : ∀ j, AreNaturallyEquivalent ((M ≫ E) ≫ F j) (M ≫ Limits.Pi.π _ j) := fun j => by
    simpa [Category.assoc] using (hE.comp_left M).comp_right (Limits.Pi.π _ j)
  exact ⟨(M ≫ E) ≫ T, F, T, M ≫ E, hF, hT, rfl, by simpa [M] using hM i,
    fun j => by simpa [M, j.2] using hM j.1⟩

section CompleteLattice

variable {L : Type u} [CompleteLattice L]

/-- Every small diagram in the underlying infinity-category of a complete lattice has a
colimit, the least upper bound of its values. -/
theorem exists_isColimitCocone_underlying (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n))
    (p : K ⟶ (underlying (MeetFam.proj L) : SSet.{u})) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c :=
  exists_isColimitCocone_of_iso MeetFam.underlyingIso.symm
    (fun _ _ q => (NerveColimit.exists_isColimitCocone_iff q).2 ⟨_, isLUB_sSup _⟩) K hK p

/-- The mapping spaces of the underlying infinity-category of a complete lattice are small. -/
theorem exists_small_homSpace_underlying
    (a b : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace (underlying (MeetFam.proj L) : SSet.{u}) a b),
        SSet.IsWeakEquivalence f :=
  exists_small_isWeakEquivalence_homSpace_of_iso MeetFam.underlyingIso.symm
    (fun a b => exists_small_isWeakEquivalence_homSpace_nerve a b) a b

/-- If a lattice has fewer than `κ` elements, a small set of `κ`-compact objects generates its
underlying infinity-category: all objects will do. -/
theorem generators_underlying_of_mk_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hL : Cardinal.mk L < κ) :
    ∃ S : Set ((underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌), Small.{u} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{u} κ s) ∧
      ∀ x : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌,
        ∃ (K : SSet.{u}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ underlying (MeetFam.proj L))
          (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{u} κ K ∧
            (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ SSet.IsColimitCocone c ∧ coconeApex c = x := by
  refine exists_generators_of_iso MeetFam.underlyingIso.symm
    ⟨Set.univ, inferInstance, fun s _ => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective s
    exact isCardinalCompact_nerve_of_mk_lt hκ hL y
  · let q : (Δ[0] : SSet.{u}) ⟶ nerve L := const x
    have hr : (Set.range fun k : (Δ[0] : SSet.{u}) _⦋0⦌ => nerveEquiv (q.app _ k)) =
        {nerveEquiv x} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact congrArg nerveEquiv (InitialVertex.const_app_zero x k)
      · rintro rfl
        exact ⟨stdSimplex.obj₀Equiv.symm 0,
          congrArg nerveEquiv (InitialVertex.const_app_zero x _)⟩
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound q (nerveEquiv x)
      fun k => (congrArg nerveEquiv (InitialVertex.const_app_zero x k)).le
    exact ⟨Δ[0], fun _ => inferInstance, q, c, isCardinalFiltered_point κ, fun _ => trivial,
      (isColimitCocone_nerve_iff_isLUB q c).2 (by rw [hr, hc]; exact isLUB_singleton),
      nerveEquiv.injective hc⟩

/-- A tensor functor of the meet carries a colimit cocone to a colimit cocone when the meet
with every element commutes with the least upper bound of the values of the diagram. -/
theorem mapsToColimit_of_isTensorFunctor {n : ℕ} {i : Fin n}
    {V : {j : Fin n // j ≠ i} → (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌}
    {G : (underlying (MeetFam.proj L) : SSet.{u}) ⟶ underlying (MeetFam.proj L)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (MeetFam.proj L) (NFin.rho n)
      (NFin.fold n) i V G) {K : SSet.{u}} {p : K ⟶ (underlying (MeetFam.proj L) : SSet.{u})}
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    (h : ∀ (a x : L) (f : K _⦋0⦌ → L),
      IsLUB (Set.range f) x → IsLUB (Set.range fun k => f k ⊓ a) (x ⊓ a)) :
    MapsToColimit G c := by
  rw [MeetFam.eq_of_isTensorFunctor hG]
  refine (mapsToColimit_of_isIso _ hc).comp fun c' hc' => MapsToColimit.comp ?_
    fun c'' hc'' => mapsToColimit_of_isIso _ hc''
  rw [mapsToColimit_nerve_iff_isLUB]
  exact h _ _ _ ((isColimitCocone_nerve_iff_isLUB _ c').1 hc')

/-- In a distributive complete lattice the meet with an object preserves the colimits of all
diagrams with finitely many objects, in particular the empty colimit and finite coproducts. -/
theorem mapsToColimit_of_finite (hd : ∀ a b c : L, (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c) {n : ℕ}
    {i : Fin n} {V : {j : Fin n // j ≠ i} → (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌}
    {G : (underlying (MeetFam.proj L) : SSet.{u}) ⟶ underlying (MeetFam.proj L)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (MeetFam.proj L) (NFin.rho n)
      (NFin.fold n) i V G) {K : SSet.{u}} [Finite (K _⦋0⦌)]
    {p : K ⟶ (underlying (MeetFam.proj L) : SSet.{u})} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) : MapsToColimit G c := by
  classical
  refine mapsToColimit_of_isTensorFunctor hG hc fun a x f hx => ?_
  have := Fintype.ofFinite (K _⦋0⦌)
  have key : ∀ s : Finset (K _⦋0⦌), s.sup f ⊓ a = s.sup fun k => f k ⊓ a := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s _ ih => simp [Finset.sup_insert, hd, ih]
  obtain rfl := hx.unique isLUB_iSup
  rw [← Finset.sup_univ_eq_iSup, key, Finset.sup_univ_eq_iSup]
  exact isLUB_iSup

end CompleteLattice

/-- In a frame the meet with an object preserves all small colimits. -/
theorem preservesSmallColimits_of_frame {L : Type u} [Order.Frame L] {n : ℕ} {i : Fin n}
    {V : {j : Fin n // j ≠ i} → (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌}
    {G : (underlying (MeetFam.proj L) : SSet.{u}) ⟶ underlying (MeetFam.proj L)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (MeetFam.proj L) (NFin.rho n)
      (NFin.fold n) i V G) : SSet.PreservesSmallColimits.{w} G :=
  fun _ _ _ _ hc => mapsToColimit_of_isTensorFunctor hG hc fun a x f hx => by
    obtain rfl := hx.unique isLUB_iSup
    rw [iSup_inf_eq]
    exact isLUB_iSup

/-! ### Open sets of sequences in an uncountable discrete space -/

/-- An uncountable set of letters, to be read with the discrete topology. -/
def Letter : Type := Set ℕ

/-- The letters are a discrete space. -/
instance : TopologicalSpace Letter := ⊥

/-- The letters are a discrete space. -/
instance : DiscreteTopology Letter := ⟨rfl⟩

/-- The space of infinite sequences of letters, with the product topology. -/
abbrev Sequences : Type := ℕ → Letter

/-- A countable set of letters is not everything. -/
theorem exists_notMem_of_countable {C : Set Letter} (hC : C.Countable) : ∃ a, a ∉ C := by
  by_contra! h
  have hu : (Set.univ : Set Letter).Countable := hC.mono fun a _ => h a
  have hc : Cardinal.mk (Set ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 hu)
  rw [Cardinal.mk_set, Cardinal.mk_nat] at hc
  exact hc.not_gt (Cardinal.cantor _)

/-- In the open sets of sequences of letters, the least element is the only `ℵ₁`-compact one: a
nonempty open set contains a basic one, which is the disjoint union of uncountably many smaller
ones, so it is the least upper bound of a countably directed set of proper open subsets. -/
theorem eq_bot_of_isCardinalCompact (U : TopologicalSpace.Opens Sequences)
    (hU : IsCardinalCompact.{0} ℵ₁ (X := nerve (TopologicalSpace.Opens Sequences))
      (nerveEquiv.symm U)) : U = ⊥ := by
  by_contra hne
  obtain ⟨x, hx⟩ : (U : Set Sequences).Nonempty := by
    by_contra h
    exact hne (TopologicalSpace.Opens.ext (by simpa [Set.not_nonempty_iff_eq_empty] using h))
  obtain ⟨_, ⟨y, n, rfl⟩, hxy, hyU⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ => Letter).exists_subset_of_mem_open hx U.isOpen
  let part : Set Letter → TopologicalSpace.Opens Sequences := fun C =>
    ⟨((U : Set Sequences) \ PiNat.cylinder y n) ∪ (PiNat.cylinder y n ∩ {z | z n ∈ C}), by
      have hcl : IsClosed (PiNat.cylinder y n) := by
        have he : PiNat.cylinder y n = ⋂ i : Fin n, (fun z : Sequences => z i) ⁻¹' {y i} := by
          ext z
          simp [PiNat.mem_cylinder_iff, Fin.forall_iff]
        rw [he]
        exact isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply _)
      exact (U.isOpen.sdiff hcl).union ((PiNat.isOpen_cylinder _ y n).inter
        ((isOpen_discrete C).preimage (continuous_apply n)))⟩
  have hmono : Monotone part := fun C D hCD z hz => hz.imp id fun h => ⟨h.1, hCD h.2⟩
  let T : Set (TopologicalSpace.Opens Sequences) := part '' {C | C.Countable}
  let p : nerve T ⟶ nerve (TopologicalSpace.Opens Sequences) :=
    nerveMap (Monotone.functor (f := fun t : T => (t : TopologicalSpace.Opens Sequences))
      fun _ _ h => h)
  have hp : ∀ k : (nerve T) _⦋0⦌, nerveEquiv (p.app _ k) =
      ((nerveEquiv k : T) : TopologicalSpace.Opens Sequences) := fun _ => rfl
  have hle : ∀ t ∈ T, t ≤ U := by
    rintro _ ⟨C, -, rfl⟩ z (hz | hz)
    exacts [hz.1, hyU hz.1]
  have hlub : IsLUB T U := by
    refine ⟨hle, fun b hb z hz => ?_⟩
    by_cases hzy : z ∈ PiNat.cylinder y n
    · exact hb ⟨{z n}, Set.countable_singleton _, rfl⟩ (Or.inr ⟨hzy, rfl⟩)
    · exact hb ⟨∅, Set.countable_empty, rfl⟩ (Or.inl ⟨hz, hzy⟩)
  have hrange : (Set.range fun k : (nerve T) _⦋0⦌ => nerveEquiv (p.app _ k)) = T := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact (nerveEquiv k : T).2
    · intro hz
      exact ⟨nerveEquiv.symm ⟨z, hz⟩, (hp _).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _))⟩
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p U
    fun k => (hp k).trans_le (hle _ (nerveEquiv k : T).2)
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hrange, hc]
    exact hlub
  have hfil : SSet.IsCardinalFiltered.{0} ℵ₁ (nerve T) := by
    refine (SSet.isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS => ?_
    have hSc : Countable S := by
      rw [← Cardinal.mk_le_aleph0_iff]
      rw [hasCardinalLT_iff_cardinal_mk_lt, ← Cardinal.succ_aleph0] at hS
      exact Order.lt_succ_iff.1 hS
    choose C hC hCt using fun t : T => t.2
    refine ⟨⟨part (⋃ t : S, C t.1), ⟨_, Set.countable_iUnion fun t => hC _, rfl⟩⟩,
      fun t ht => ?_⟩
    show (t : TopologicalSpace.Opens Sequences) ≤ _
    rw [← hCt t]
    exact hmono (Set.subset_iUnion (fun t : S => C t.1) ⟨t, ht⟩)
  obtain ⟨k, hk⟩ := exists_le_app_of_compact Cardinal.aleph0_lt_aleph_one.le hU
    (fun _ => inferInstance) hfil hcol hc.ge
  obtain ⟨C, hC, hCk⟩ := (nerveEquiv k : T).2
  obtain ⟨a, ha⟩ := exists_notMem_of_countable hC
  have hmem : Function.update y n a ∈ PiNat.cylinder y n := PiNat.update_mem_cylinder y n a
  have hz : Function.update y n a ∈ part C := by
    rw [hCk, ← hp k]
    exact hk (hyU hmem)
  rcases hz with hz | hz
  · exact hz.2 hmem
  · exact ha (by simpa using hz.2)

/-- No small set of `ℵ₁`-compact objects generates the underlying infinity-category of the open
sets of sequences of letters. -/
theorem not_generators_underlying_opens :
    ¬ ∃ S : Set ((underlying (MeetFam.proj (TopologicalSpace.Opens Sequences)) : SSet.{0}) _⦋0⦌),
      Small.{0} S ∧ (∀ s ∈ S, SSet.IsCardinalCompact.{0} ℵ₁ s) ∧
        ∀ x, ∃ (K : SSet.{0}) (_ : ∀ n, Small.{0} (K.obj n)) (p : K ⟶ _)
          (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{0} ℵ₁ K ∧
            (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ SSet.IsColimitCocone c ∧ coconeApex c = x := by
  intro h
  obtain ⟨S, -, hcomp, hgen⟩ := exists_generators_of_iso MeetFam.underlyingIso h
  obtain ⟨K, -, p, c, -, hp, hcol, hx⟩ := hgen (nerveEquiv.symm ⊤)
  have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hcol
  rw [hx, Equiv.apply_symm_apply] at hl
  have hb : (⊥ : TopologicalSpace.Opens Sequences) ∈
      upperBounds (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) := by
    rintro _ ⟨k, rfl⟩
    refine le_of_eq (eq_bot_of_isCardinalCompact _ ?_)
    rw [show nerveEquiv.symm (nerveEquiv (p.app (op ⦋0⦌) k)) = p.app (op ⦋0⦌) k from
      nerveEquiv.symm_apply_apply _]
    exact hcomp _ (hp k)
  have := hl.2 hb (show (fun _ => (∅ : Set ℕ) : Sequences) ∈ (⊤ : TopologicalSpace.Opens Sequences)
    from trivial)
  exact this

/-! ### A countable distributive lattice that is no frame -/

/-- The pairs of natural numbers, ordered componentwise, with a least and a greatest element
added. -/
abbrev CountableLattice : Type := WithTop (WithBot (Bool → ℕ))

/-- The lattice of pairs with bounds added is distributive. -/
theorem countableLattice_distrib (a b c : CountableLattice) :
    (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c :=
  inf_sup_right a b c

/-- The lattice of pairs with bounds added has fewer than `ℵ₁` elements. -/
theorem mk_countableLattice_lt : Cardinal.mk CountableLattice < ℵ₁ := by
  have : Countable CountableLattice :=
    inferInstanceAs (Countable (Option (Option (Bool → ℕ))))
  exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one

/-- In the lattice of pairs with bounds added, the meet with `(0, 1)` does not preserve the
least upper bound of the pairs `(n, 0)`, which is the greatest element. -/
theorem exists_not_preservesSmallColimits_countableLattice :
    ∃ (V : (underlying (MeetFam.proj CountableLattice) : SSet.{0}) _⦋0⦌)
      (G : (underlying (MeetFam.proj CountableLattice) : SSet.{0}) ⟶
        underlying (MeetFam.proj CountableLattice)),
      IsCompatibleWithColimitsOfShape.IsTensorFunctor (MeetFam.proj CountableLattice)
        (NFin.rho 2) (NFin.fold 2) 1 (fun _ => V) G ∧
      ¬ SSet.PreservesSmallColimits.{0} G := by
  let v : CountableLattice :=
    (((fun b => cond b 0 1 : Bool → ℕ) : WithBot (Bool → ℕ)) : CountableLattice)
  let o : CountableLattice := (((fun _ => 0 : Bool → ℕ) : WithBot (Bool → ℕ)) : CountableLattice)
  let s : ℕ → CountableLattice := fun m =>
    (((fun b => cond b m 0 : Bool → ℕ) : WithBot (Bool → ℕ)) : CountableLattice)
  have hs : Monotone s := fun m m' h =>
    WithTop.coe_le_coe.2 (WithBot.coe_le_coe.2 fun b => by cases b <;> simp [h])
  have htop : IsLUB (Set.range s) ⊤ := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    induction b using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe b =>
      exfalso
      induction b using WithBot.recBotCoe with
      | bot => exact WithBot.not_coe_le_bot _ (WithTop.coe_le_coe.1 (hb ⟨0, rfl⟩))
      | coe b =>
        exact Nat.not_succ_le_self (b true)
          (WithBot.coe_le_coe.1 (WithTop.coe_le_coe.1 (hb ⟨b true + 1, rfl⟩)) true)
  let e := MeetFam.underlyingIso (L := CountableLattice)
  let V := e.inv.app (op ⦋0⦌) (nerveEquiv.symm v)
  have hV : MeetFam.val V = v :=
    (congrArg nerveEquiv ((e.app (op ⦋0⦌)).toEquiv.apply_symm_apply _)).trans
      (nerveEquiv.apply_symm_apply v)
  obtain ⟨G, hG⟩ := exists_isTensorFunctor
    (MeetFam.proj CountableLattice) 2 1 (fun _ => V)
  refine ⟨V, G, hG, fun hpres => ?_⟩
  let a : CountableLattice := Finset.univ.inf fun _ : {j : Fin 2 // j ≠ 1} => MeetFam.val V
  have ha : a = v := (Finset.inf_const ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ _).trans hV
  have hFG : e.inv ≫ G ≫ e.hom = nerveMap (MeetFam.monotone_inf_right a).functor := by
    rw [MeetFam.eq_of_isTensorFunctor hG]
    simp [e, a]
  let q : nerve ℕ ⟶ nerve CountableLattice := nerveMap hs.functor
  have hr : (Set.range fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv (q.app _ k)) = Set.range s :=
    nerveEquiv.surjective.range_comp s
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound q ⊤ fun _ => le_top
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hr, hc]
    exact htop
  have h1 : MapsToColimit (e.inv ≫ G ≫ e.hom) c :=
    (mapsToColimit_of_isIso e.inv hcol).comp fun c' hc' =>
      MapsToColimit.comp (hpres (nerve ℕ) (fun _ => inferInstance) _ c' hc')
        fun c'' hc'' => mapsToColimit_of_isIso e.hom hc''
  rw [hFG, mapsToColimit_nerve_iff_isLUB] at h1
  have hb : o ∈ upperBounds (Set.range fun k : (nerve ℕ) _⦋0⦌ =>
      nerveEquiv ((q ≫ nerveMap (MeetFam.monotone_inf_right a).functor).app _ k)) := by
    rintro _ ⟨k, rfl⟩
    show s (nerveEquiv k) ⊓ a ≤ o
    rw [ha]
    exact WithTop.coe_le_coe.2 (WithBot.coe_le_coe.2 fun b => by cases b <;> simp)
  have h2 : nerveEquiv (coconeApex c) ⊓ a ≤ o := h1.2 hb
  rw [hc, top_inf_eq, ha] at h2
  exact Nat.not_succ_le_zero 0 (WithBot.coe_le_coe.1 (WithTop.coe_le_coe.1 h2) false)

end FoundationalLemmas.TensorPresentable
