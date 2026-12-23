/-
The wheeled symmetrization of diagrams on some of the colours of the coloured open diagrams.
-/
import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.Wheeling.LegsOnlyKernel
import Canon.Lemmas.Jacobi.Wheeling.WheeledEmbed
import Canon.Lemmas.Jacobi.Parallel.StrandTheta
import Canon.Lemmas.Jacobi.Wheeling.StrutWheeling

/-!
# Changes of colours and the wheeled symmetrization

An injective change of the colours of open diagrams is the passage to more colours. Hence it
commutes with the wheeled symmetrization when it is increasing, and its values have legs at the
colours of its range only. An open diagram at one colour goes to its wheeled symmetrization on
one strand, placed at the strand of that colour.

## Main results

* `Jacobi.GaussianParts.recolour_eq_embedSites`: an injective change of colours.
* `Jacobi.wheeledSymmetrization_recolourHom`: the wheeled symmetrization after an increasing
  change of colours.
* `Jacobi.wheeledSymmetrization_atColour`: the wheeled symmetrization at one colour.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Function

/-- Every diagram has its legs at some of all the sites. -/
theorem TangleSpace.mem_legsOnly_univ {R : Type*} [CommRing R] {S : Type} {κ : S → SiteKind}
    (x : TangleSpace R κ) :
    x ∈ legsOnly R κ (Set.univ : Set S) := by
  induction x using TangleSpace.induction_on with
  | h0 => exact Submodule.zero_mem _
  | hadd a b ha hb => exact Submodule.add_mem _ ha hb
  | hsmul c a ha => exact Submodule.smul_mem _ c ha
  | hof D => exact of_mem_legsOnly fun c hc => absurd (Set.mem_univ c) hc

namespace GaussianParts

variable {k : Type*} [CommRing k] {q : ℕ} {S : Type} {κ : S → SiteKind}

/-- An injective change of colours is the passage to more colours. -/
theorem recolour_eq_embedSites (hκ : ∀ s, κ s = SiteKind.asterisk) {f : S → Colour q}
    {r : Colour q → Option S} (h : IsPartialInv f r) (x : TangleSpace k κ) :
    recolour hκ f x = embedSites k κ (colourKinds q) h
      (fun s => (colourKinds_eq q (f s)).trans (hκ s).symm) x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [recolour_of, embedSites_of, of_eq_openClass]
    refine congrArg (fun c => openClass k c (D.graph.cls k)) (funext fun l => ?_)
    refine ((D.embedSites h).site_eq_of_mem ?_).symm
    rw [embedSites_legs_apply]
    exact D.mem_legs_site l

variable [Invertible (2 : k)]

/-- An open diagram at a colour is the passage from the one colour to the colours. -/
theorem atColour_eq_embedSites (c : Colour q) (x : OpenSpace k) :
    atColour k c x = embedSites k (fun _ : Unit => SiteKind.asterisk) (colourKinds q)
      (isPartialInv_const_unit c) (fun _ => colourKinds_eq q c) x :=
  recolour_eq_embedSites unitKinds_eq (isPartialInv_const_unit c) x

/-- The strut at one colour is the coloured strut of that colour. -/
theorem atColour_strut (c : Colour q) :
    atColour k c (of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut) =
      colouredStrut k c c := by
  rw [atColour_eq_embedSites, embedSites_of, colouredStrut]
  refine congrArg (of k _) (mk_legs_congr _ (funext fun s => ?_) ..)
  change (if s = c then some () else none).elim [] SmallDiagram.strut.legs =
    (if s = c then [(0 : Fin 2)] else []) ++ (if s = c then [1] else [])
  by_cases hs : s = c <;> simp [hs] <;> rfl

end GaussianParts

namespace GaussianParts

variable {k : Type*} [CommRing k] {p q : ℕ}

/-- The change of colours of a coloured strut. -/
theorem recolourHom_colouredStrut (f : Colour p → Colour q) (x y : Colour p) :
    recolourHom f (colouredStrut k x y) = colouredStrut k (f x) (f y) := by
  rw [recolourHom, AlgHom.ofLinearMap_apply, colouredStrut, recolour_of, colouredStrut,
    of_eq_openClass]
  refine congrArg (fun c => openClass k c ((SmallDiagram.strandChord (f x) (f y)).graph.cls k))
    (funext fun l => ?_)
  have h : ∀ {r : ℕ} (a b : Colour r),
      (0 : Fin 2) ∈ (SmallDiagram.strandChord a b).legs a ∧
        (1 : Fin 2) ∈ (SmallDiagram.strandChord a b).legs b := fun a b =>
    ⟨List.mem_append_left _ (by rw [if_pos rfl]; exact List.mem_singleton_self _),
      List.mem_append_right _ (by rw [if_pos rfl]; exact List.mem_singleton_self _)⟩
  have hl : ∀ i : Fin 2, f ((SmallDiagram.strandChord x y).site i) =
      (SmallDiagram.strandChord (f x) (f y)).site i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (congrArg f (TangleDiagram.site_eq_of_mem _ (h x y).1)).trans
        (TangleDiagram.site_eq_of_mem _ (h (f x) (f y)).1).symm
    · exact (congrArg f (TangleDiagram.site_eq_of_mem _ (h x y).2)).trans
        (TangleDiagram.site_eq_of_mem _ (h (f x) (f y)).2).symm
  exact hl l

/-- The legs of a diagram passed to more colours lie at colours in the range. -/
theorem recolour_mem_legsOnly {S : Type} {κ : S → SiteKind}
    (hκ : ∀ s, κ s = SiteKind.asterisk) {f : S → Colour q}
    {r : Colour q → Option S} (h : IsPartialInv f r) {T : Set (Colour q)}
    (hT : ∀ s, f s ∈ T) (x : TangleSpace k κ) :
    recolour hκ f x ∈ legsOnly k (colourKinds q) T := by
  rw [recolour_eq_embedSites hκ h]
  exact legsOnly_mono (Set.image_subset_iff.2 fun s _ => hT s)
    (embedSites_mem_legsOnly h _ (mem_legsOnly_univ x))

end GaussianParts

open GaussianParts

/-- Placing at a strand is the passage from one strand to the strands. -/
theorem TangleSpace.placeAt_eq_embedSites (R : Type*) [CommRing R] {S : Type} [DecidableEq S]
    (c : S) (z : TangleSpace R (fun _ : Unit => SiteKind.interval)) :
    placeAt R (fun _ : S => SiteKind.interval) c rfl z =
      embedSites R (fun _ : Unit => SiteKind.interval) (fun _ : S => SiteKind.interval)
        (isPartialInv_const_unit c) (fun _ => rfl) z := by
  induction z using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hsmul a u hu => simp only [map_smul, hu]
  | hof D =>
    rw [embedSites_of, placeAt_of]
    refine (congrArg (of R _) (mk_legs_congr _ (funext fun s => ?_) ..)).symm
    change (if s = c then some () else none).elim [] D.legs = (D.placeAt c).legs s
    by_cases hs : s = c
    · subst hs
      rw [if_pos rfl, placeAt_legs_self]
      rfl
    · rw [if_neg hs, placeAt_legs_of_ne c D hs]
      rfl

variable {k : Type*} [Field k] [CharZero k]

/-- **The wheeled symmetrization after an increasing change of colours.** -/
theorem wheeledSymmetrization_recolourHom {n m : ℕ} {e : Fin n → Fin m}
    {r : Fin m → Option (Fin n)} (h : IsPartialInv e r) (he : StrictMono e)
    (x : TangleSpace k (colourKinds n)) :
    wheeledSymmetrization k m (recolourHom e x) =
      embedSites k (fun _ : Fin n => SiteKind.interval) (fun _ : Fin m => SiteKind.interval) h
        (fun _ => rfl) (wheeledSymmetrization k n x) := by
  rw [recolourHom, AlgHom.ofLinearMap_apply, recolour_eq_embedSites _ h]
  exact wheeledSymmetrization_embedSites k h he x

/-- **The wheeled symmetrization at one colour** is the wheeled symmetrization on one strand,
placed at the strand of that colour. -/
theorem wheeledSymmetrization_atColour {m : ℕ} (c : Fin m) (b : OpenSpace k) :
    wheeledSymmetrization k m (atColour k c b) =
      placeAt k (fun _ : Fin m => SiteKind.interval) c rfl
        (lineSymmetrization k (wheelingMap k () (Or.inl rfl) b)) := by
  set hp := isPartialInv_const_unit c
  have hlist : (List.finRange m).filterMap (fun s => if s = c then some () else none) = [()] := by
    refine (List.eq_replicate_iff (n := 1)).2 ⟨?_, fun _ _ => rfl⟩
    rw [List.length_filterMap_eq_countP, List.countP_congr (q := fun s => s == c) (fun s _ => by
      by_cases hs : s = c <;> simp [hs])]
    exact List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange c)
  rw [atColour_eq_embedSites, wheeledSymmetrization, LinearMap.comp_apply,
    wheelingOver_embedSites k _ (colourKinds m) hp (fun _ => colourKinds_eq m c) (List.finRange m) _
      fun _ _ => Or.inl rfl]
  rw [wheelingOver_congr (κT := fun _ : Unit => SiteKind.asterisk) k hlist _
    fun _ _ => Or.inl rfl]
  rw [symmetrization_embedSites k hp (fun _ => colourKinds_eq m c) (fun _ => rfl)
    (κT' := fun _ : Unit => SiteKind.interval) (lT := [()])
    (rest := (List.finRange m).filter fun s => !decide (s = c)) _ (List.nodup_singleton ()) ?_
    (fun s hs => ?_) _ _ (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_singleton.2 (Subsingleton.elim t ())) ht),
    ← placeAt_eq_embedSites k c]
  · refine congrArg _ ?_
    change symmetrization k [()] _ _ _ _ _ (wheelingMap k () _ b) = lineSymmetrization k _
    refine LinearMap.congr_fun (TangleSpace.hom_ext fun D => ?_) _
    rw [symmetrization_of, lineSymmetrization, symmetrizationAt]
    erw [TangleSpace.lift_of]
    rw [TangleDiagram.reorderings_cons, TangleDiagram.reorderings_nil, List.flatMap_singleton,
      List.map_map, List.map_singleton, List.prod_singleton]
    rfl
  · refine (List.filter_append_perm (fun s => !decide (s = c)) (List.finRange m)).symm.trans
      (List.Perm.append_left _ ?_)
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) (by simp)).mpr
      fun s => ?_
    simp [eq_comm]
  · have hs' := (List.mem_filter.1 hs).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hs'
    rw [if_neg hs']

end Jacobi

end
