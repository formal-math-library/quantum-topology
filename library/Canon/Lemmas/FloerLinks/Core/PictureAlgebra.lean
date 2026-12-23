/-
The algebra that makes maps of movies between pictures into maps of link cobordisms.
-/
import Canon.Knot.CobordismReverse
import Canon.Lemmas.FloerLinks.Ball.LinkMaps
import Canon.Lemmas.FloerLinks.Ball.MovieCore
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Lasagna.PictureEvents
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# From maps of movies to maps of link cobordisms

Tracks of pictures are invertible, so a cobordism between links is, through pictures of its ends,
a cobordism between drawn links.  If each of these has exactly one map, of the known bidegree, the
homology of a link is read bijectively at each picture and every link cobordism has exactly one
map.

## Main results

* `FloerLinks.Ball.eval_bijective`: evaluation at a picture is bijective.
* `FloerLinks.Ball.hasLinkMaps`: the maps of link cobordisms.
-/

open FoamCat Knot
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FloerLinks.Ball

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n a b c : ℕ}
  {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b}
  {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}

/-! ## The cobordisms between pictures -/

/-- The track of a picture cancels on the left. -/
theorem cancel_picture_track (P : LinkPicture L)
    {S S' : LinkCobordism P.target.link L₀}
    (h : (P.track.stack S).IsotopicB (P.track.stack S')) : S.IsotopicB S' := by
  obtain ⟨A, B, φ, hφ⟩ := P.isTrack
  have e : ∀ T : LinkCobordism P.target.link L₀,
      T.IsotopicB (P.track.reverse.stack (P.track.stack T)) := fun T =>
    isotopicB_trans (LinkCobordism.isotopic_cylinder_stack T)
      (isotopicB_trans ((isotopicB_reverse_stack hφ).stack_left T)
        (LinkCobordism.isotopic_stack_assoc _ _ _))
  exact isotopicB_trans (e S) (isotopicB_trans (h.stack_right _) (e S').symm)

/-- A cobordism of links seen between pictures of its two ends. -/
def conj (P : LinkPicture L₀) (S : LinkCobordism L₀ L₁) (Q : LinkPicture L₁) :
    LinkCobordism P.target.link Q.target.link :=
  (P.track.reverse.stack S).stack Q.track

/-- It is the cobordism, seen through the two tracks. -/
theorem isotopicB_stack_conj (P : LinkPicture L₀) (S : LinkCobordism L₀ L₁) (Q : LinkPicture L₁) :
    (P.track.stack (conj P S Q)).IsotopicB (S.stack Q.track) := by
  obtain ⟨A, B, φ, hφ⟩ := P.isTrack
  refine isotopicB_trans (LinkCobordism.isotopic_stack_assoc _ _ _).symm
    (LinkCobordism.IsotopicB.stack_left ?_ Q.track)
  exact isotopicB_trans (LinkCobordism.isotopic_stack_assoc _ _ _).symm
    (isotopicB_trans ((isotopicB_stack_reverse hφ).symm.stack_left S)
      (LinkCobordism.isotopic_cylinder_stack S).symm)

/-- The cobordism between two pictures of one link. -/
def between (P Q : LinkPicture L) : LinkCobordism P.target.link Q.target.link :=
  P.track.reverse.stack Q.track

/-- It carries the track of the one picture to that of the other. -/
theorem isotopicB_stack_between (P Q : LinkPicture L) :
    (P.track.stack (between P Q)).IsotopicB Q.track := by
  obtain ⟨A, B, φ, hφ⟩ := P.isTrack
  exact isotopicB_trans (LinkCobordism.isotopic_stack_assoc _ _ _).symm
    (isotopicB_trans ((isotopicB_stack_reverse hφ).symm.stack_left Q.track)
      (LinkCobordism.isotopic_cylinder_stack Q.track).symm)

/-! ## The Euler characteristic -/

/-- Reversed cobordisms have surfaces of the same Euler characteristic. -/
theorem eulerCharacteristic_reverse (S : LinkCobordism L₀ L₁) :
    AlgebraicTopology.eulerCharacteristic S.reverse.surface =
      AlgebraicTopology.eulerCharacteristic S.surface := by
  rw [LinkCobordism.reverse_surface]
  exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (timeFlip.image S.surface)).symm

/-! ## Maps of movies -/

/-- A map of a movie presents every isotopic cobordism. -/
theorem isMovieMap_of_isotopicB {X Y : DrawnLink} {S S' : LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (h : IsMovieMap N k X Y S f)
    (hS : S'.IsotopicB S) : IsMovieMap N k X Y S' f := by
  cases h with
  | event he h => exact .event he (isotopicB_trans hS h)
  | comp h₁ h₂ h => exact .comp h₁ h₂ (isotopicB_trans hS h)

/-- The composite of two maps of movies is one of the stack. -/
theorem isMovieMap_stack {X Y Z : DrawnLink} {S : LinkCobordism X.link Y.link}
    {T : LinkCobordism Y.link Z.link} {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    {g : KhR N k Y.diagram →ₗ[k] KhR N k Z.diagram} (hf : IsMovieMap N k X Y S f)
    (hg : IsMovieMap N k Y Z T g) : IsMovieMap N k X Z (S.stack T) (g.comp f) :=
  .comp hf hg (isotopicB_trans (LinkCobordism.isotopic_cylinder_stack _)
    (LinkCobordism.isotopic_cylinder_stack _).symm)

/-- Where each cobordism has one map, isotopic cobordisms have equal maps. -/
theorem movieMap_eq (hM : HasOneMovieMap N k) {X Y : DrawnLink}
    {S S' : LinkCobordism X.link Y.link} {f f' : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (hf : IsMovieMap N k X Y S f) (hf' : IsMovieMap N k X Y S' f') (h : S.IsotopicB S') :
    f = f' :=
  (hM X Y S).unique hf (isMovieMap_of_isotopicB hf' h)

/-- Maps from one picture agree where the cobordisms agree through its track. -/
theorem movieMap_eq_of_stack (hM : HasOneMovieMap N k) (P : LinkPicture L) {Y : DrawnLink}
    {S S' : LinkCobordism P.target.link Y.link}
    {f f' : KhR N k P.target.diagram →ₗ[k] KhR N k Y.diagram}
    (hf : IsMovieMap N k P.target Y S f) (hf' : IsMovieMap N k P.target Y S' f')
    (h : (P.track.stack S).IsotopicB (P.track.stack S')) : f = f' :=
  movieMap_eq hM hf hf' (cancel_picture_track P h)

/-! ## The characteristic of the surfaces between pictures -/

/-- The surface between two pictures has characteristic zero. -/
theorem eulerCharacteristic_between (P Q : LinkPicture L) :
    AlgebraicTopology.eulerCharacteristic (between P Q).surface = 0 := by
  obtain ⟨A, B, φ, hφ⟩ := P.isTrack
  obtain ⟨A', B', φ', hφ'⟩ := Q.isTrack
  rw [between, LinkCobordism.eulerCharacteristic_surface_stack, eulerCharacteristic_reverse, Lasagna.GlTwo.eulerCharacteristic_track hφ,
    Lasagna.GlTwo.eulerCharacteristic_track hφ', add_zero]

/-- Seen between pictures a surface keeps its characteristic. -/
theorem eulerCharacteristic_conj (P : LinkPicture L₀)
    (S : LinkCobordism L₀ L₁) (Q : LinkPicture L₁) :
    AlgebraicTopology.eulerCharacteristic (conj P S Q).surface =
      AlgebraicTopology.eulerCharacteristic S.surface := by
  obtain ⟨A, B, φ, hφ⟩ := P.isTrack
  obtain ⟨A', B', φ', hφ'⟩ := Q.isTrack
  rw [conj, LinkCobordism.eulerCharacteristic_surface_stack,
    LinkCobordism.eulerCharacteristic_surface_stack, eulerCharacteristic_reverse, Lasagna.GlTwo.eulerCharacteristic_track hφ,
    Lasagna.GlTwo.eulerCharacteristic_track hφ', add_zero, zero_add]

/-! ## Evaluation -/

/-- A class of one bidegree has its values in that bidegree. -/
theorem eval_mem_part {x : LinkKhR N k L} {p : ℤ × ℤ} (hx : x ∈ LinkKhR.part L p)
    (P : LinkPicture L) : LinkKhR.eval P x ∈ KhR.part N k P.target.diagram p := by
  obtain ⟨v, rfl⟩ := hx
  exact ⟨v.1 P, (LinkKhR.eval_lof v P).symm⟩

/-- A class with all values in one bidegree has it. -/
theorem mem_part_of_forall {x : LinkKhR N k L} {p : ℤ × ℤ}
    (h : ∀ P, LinkKhR.eval P x ∈ KhR.part N k P.target.diagram p) : x ∈ LinkKhR.part L p := by
  classical
  refine ⟨DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x,
    LinkKhR.ext_eval fun P => ?_⟩
  obtain ⟨v, hv⟩ := h P
  rw [← hv]
  refine (LinkKhR.eval_lof _ P).trans (congrArg _ ?_)
  show (DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x).1 P = v
  rw [← LinkKhR.component_eval, ← hv, KhR.proj_of_self]

/-- Evaluation at a picture is injective. -/
theorem eval_injective (hM : HasOneMovieMap N k) (P : LinkPicture L) :
    Function.Injective (LinkKhR.eval (N := N) (k := k) P) := fun x y h =>
  LinkKhR.ext_eval fun Q => by
    obtain ⟨f, hf, -⟩ := hM P.target Q.target (between P Q)
    rw [← LinkKhR.map_eval_eq x hf (isotopicB_stack_between P Q), h,
      LinkKhR.map_eval_eq y hf (isotopicB_stack_between P Q)]

/-- **Evaluation at a picture is bijective.** -/
theorem eval_bijective (hM : HasOneMovieMap N k) (hD : HasMovieDegree N k)
    (P : LinkPicture L) : Function.Bijective (LinkKhR.eval (N := N) (k := k) P) := by
  classical
  refine ⟨eval_injective hM P, fun y => ?_⟩
  induction y using KhR.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add y₁ y₂ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, map_add _ _ _⟩
  | of i j v =>
    choose f hf _ using fun Q : LinkPicture L => hM P.target Q.target (between P Q)
    have hdeg : ∀ Q, f Q (KhR.of N k _ i j v) ∈ KhR.part N k Q.target.diagram (i, j) := fun Q => by
      have h := hD _ _ _ _ (hf Q) (i, j) _ ⟨v, rfl⟩
      rwa [eulerCharacteristic_between, mul_zero, show ((0, 0) : ℤ × ℤ) = 0 from rfl,
        add_zero] at h
    choose w hw using hdeg
    have hmem : w ∈ LinkKhR.family N k L (i, j) := by
      intro A B S g hg hS
      rw [hw A, hw B]
      refine LinearMap.congr_fun (movieMap_eq_of_stack hM P (isMovieMap_stack (hf A) hg) (hf B)
        (isotopicB_trans (LinkCobordism.isotopic_stack_assoc _ _ _).symm ?_))
        (KhR.of N k _ i j v)
      exact isotopicB_trans ((isotopicB_stack_between P A).stack_left S)
        (isotopicB_trans hS (isotopicB_stack_between P B).symm)
    refine ⟨DirectSum.lof k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) (i, j) ⟨w, hmem⟩, ?_⟩
    rw [LinkKhR.eval_lof, hw P]
    exact LinearMap.congr_fun (movieMap_eq_of_stack hM P (hf P) (isMovieMap_cylinder k P.target)
      (isotopicB_trans (isotopicB_stack_between P P)
        (LinkCobordism.isotopic_stack_cylinder P.track))) _

/-! ## Maps of link cobordisms -/

/-- **One movie map for each cobordism of drawn links gives the maps of all link cobordisms.** -/
theorem hasLinkMaps (hP : HasPictures) (hM : HasOneMovieMap N k) (hD : HasMovieDegree N k) :
    HasLinkMaps N k where
  existsUnique {a b L M} S := by
    obtain ⟨P⟩ := hP a L
    obtain ⟨Q⟩ := hP b M
    obtain ⟨f, hf, -⟩ := hM P.target Q.target (conj P S Q)
    let e : LinkKhR N k M ≃ₗ[k] KhR N k Q.target.diagram :=
      LinearEquiv.ofBijective (LinkKhR.eval Q) (eval_bijective hM hD Q)
    have hg : ∀ x, LinkKhR.eval Q (e.symm (f (LinkKhR.eval P x))) = f (LinkKhR.eval P x) :=
      fun x => e.apply_symm_apply _
    refine ⟨e.symm.toLinearMap.comp (f.comp (LinkKhR.eval P)), fun x P' Q' S₁ f₁ hf₁ h₁ => ?_,
      fun g hgS => LinearMap.ext fun x => eval_injective hM Q ?_⟩
    · obtain ⟨u, hu, -⟩ := hM P.target P'.target (between P P')
      obtain ⟨v, hv, -⟩ := hM Q.target Q'.target (between Q Q')
      show f₁ (LinkKhR.eval P' x) = LinkKhR.eval Q' (e.symm (f (LinkKhR.eval P x)))
      rw [← LinkKhR.map_eval_eq x hu (isotopicB_stack_between P P'),
        ← LinkKhR.map_eval_eq _ hv (isotopicB_stack_between Q Q'), hg]
      refine LinearMap.congr_fun (movieMap_eq_of_stack hM P (isMovieMap_stack hu hf₁)
        (isMovieMap_stack hf hv) ?_) (LinkKhR.eval P x)
      refine isotopicB_trans ?_ (isotopicB_trans
        ((isotopicB_stack_conj P S Q).symm.stack_left (between Q Q'))
        (LinkCobordism.isotopic_stack_assoc _ _ _))
      refine isotopicB_trans (LinkCobordism.isotopic_stack_assoc _ _ _).symm
        (isotopicB_trans ((isotopicB_stack_between P P').stack_left S₁)
          (isotopicB_trans h₁ ?_))
      exact isotopicB_trans ((isotopicB_stack_between Q Q').symm.stack_right S)
        (LinkCobordism.isotopic_stack_assoc _ _ _).symm
    · exact (hgS x P Q _ f hf (isotopicB_stack_conj P S Q)).symm.trans (hg x).symm
  isotopic {a b L M S S' g} h hg := fun x P Q S₁ f hf h₁ =>
    hg x P Q S₁ f hf (isotopicB_trans h₁ (h.symm.stack_left Q.track))
  stack {a b c L M R S T g h} hg hh := fun x P Q S₁ f hf h₁ => by
    obtain ⟨O⟩ := hP b M
    obtain ⟨u, hu, -⟩ := hM P.target O.target (conj P S O)
    obtain ⟨v, hv, -⟩ := hM O.target Q.target (conj O T Q)
    rw [LinearMap.comp_apply, ← hh (g x) O Q _ v hv (isotopicB_stack_conj O T Q),
      ← hg x P O _ u hu (isotopicB_stack_conj P S O)]
    refine LinearMap.congr_fun (movieMap_eq_of_stack hM P hf (isMovieMap_stack hu hv) ?_) _
    refine isotopicB_trans h₁ (isotopicB_trans (LinkCobordism.isotopic_stack_assoc _ _ _)
      (isotopicB_trans ((isotopicB_stack_conj O T Q).symm.stack_right S) ?_))
    exact isotopicB_trans (LinkCobordism.isotopic_stack_assoc _ _ _).symm
      (isotopicB_trans ((isotopicB_stack_conj P S O).symm.stack_left _)
        (LinkCobordism.isotopic_stack_assoc _ _ _))
  cylinder L := isKhRMap_cylinder N k
  mem_part {a b L M S g} hg := fun p x hx => mem_part_of_forall fun Q => by
    obtain ⟨P⟩ := hP a L
    obtain ⟨f, hf, -⟩ := hM P.target Q.target (conj P S Q)
    rw [← hg x P Q _ f hf (isotopicB_stack_conj P S Q), ← eulerCharacteristic_conj P S Q]
    exact hD _ _ _ _ hf p _ (eval_mem_part hx P)

end FloerLinks.Ball

end
